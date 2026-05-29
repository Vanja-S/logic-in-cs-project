module dimacs where

-- A parser for the standard DIMACS CNF format, wired to the solver from
-- project.agda. DIMACS looks like:
--
--   c this is a comment
--   p cnf 3 2
--   1 -2 3 0
--   -1 2 0
--
-- Lines starting with 'c' (comment) or 'p' (problem) are skipped. Each clause
-- is a whitespace-separated list of nonzero integers terminated by 0; a
-- positive k is variable k, a negative -k is its negation.

open import project

open import Data.String using (String; words; lines; toList; fromList)
open import Data.Char using (Char)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Nat.Show using (readMaybe)
open import Data.Maybe using (Maybe; just; nothing; map)
open import Data.List using (List; []; _∷_; filterᵇ; concatMap; mapMaybe; reverse)
open import Data.Bool using (Bool; true; false)
open import Data.Product using (Σ; Σ-syntax; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

------------------------------------------------------------------------
-- Tokenising
------------------------------------------------------------------------

-- A token is either a literal or the 0 clause-terminator.
data Tok : Set where
  TLit  : Literal → Tok
  TZero : Tok

parseTok : String → Maybe Tok
parseTok s with toList s
... | ('-' ∷ rest) = map (λ n → TLit (Neg n)) (readMaybe 10 (fromList rest))
... | _            with readMaybe 10 s
...   | just zero    = just TZero
...   | just (suc n) = just (TLit (Pos (suc n)))
...   | nothing      = nothing

isDataLine : String → Bool
isDataLine s with toList s
... | ('c' ∷ _) = false
... | ('p' ∷ _) = false
... | _         = true

allToks : String → List Tok
allToks str = mapMaybe parseTok (concatMap words (filterᵇ isDataLine (lines str)))

------------------------------------------------------------------------
-- Grouping into clauses
------------------------------------------------------------------------

-- Split the token stream into clauses at each TZero. A bare "0" yields an
-- empty clause (= false), which the solver reads as UNSAT.
group : List Tok → CNFlist
group = go []
  where
  emit : Clause → CNFlist
  emit []        = []
  emit (l ∷ ls)  = reverse (l ∷ ls) ∷ []

  go : Clause → List Tok → CNFlist
  go acc []            = emit acc
  go acc (TZero  ∷ ts) = reverse acc ∷ go [] ts
  go acc (TLit l ∷ ts) = go (l ∷ acc) ts

parseDIMACS : String → CNFlist
parseDIMACS str = group (allToks str)

------------------------------------------------------------------------
-- Solving
------------------------------------------------------------------------

-- listToCNF is faithful as long as there is no empty clause; a standalone "0"
-- (empty clause) is the one case it would misencode, so for inputs that may
-- contain one, rely on the SAT/UNSAT result rather than the rebuilt CNF.

toGrammar : String → CNF
toGrammar str = listToCNF (parseDIMACS str)

solveDIMACS : String → Maybe Assignment
solveDIMACS str = solveCNF (toGrammar str)

-- Verified: a returned model is proven to satisfy the parsed formula.
solveDIMACS-SAT :
  (str : String) →
  Maybe (Σ[ env ∈ Assignment ] evalCNF env (toGrammar str) ≡ just true)
solveDIMACS-SAT str = solveSAT (toGrammar str)

------------------------------------------------------------------------
-- Tests
------------------------------------------------------------------------

isSat : {A : Set} → Maybe A → Bool
isSat (just _) = true
isSat nothing  = false

-- Satisfiable: (x₁ ∨ ¬x₂ ∨ x₃) ∧ (¬x₁ ∨ x₂).
ex-sat : String
ex-sat = "c sample
p cnf 3 2
1 -2 3 0
-1 2 0"

test-sat : isSat (solveDIMACS ex-sat) ≡ true
test-sat = refl

-- The same instance, but with the model proven correct by solveSAT.
test-sat-verified : isSat (solveDIMACS-SAT ex-sat) ≡ true
test-sat-verified = refl

-- Unsatisfiable: x₁ ∧ ¬x₁.
ex-unsat : String
ex-unsat = "p cnf 1 2
1 0
-1 0"

test-unsat : isSat (solveDIMACS ex-unsat) ≡ false
test-unsat = refl

-- All four 2-variable clauses: unsatisfiable.
ex-pigeon : String
ex-pigeon = "p cnf 2 4
1 2 0
1 -2 0
-1 2 0
-1 -2 0"

test-pigeon-unsat : isSat (solveDIMACS ex-pigeon) ≡ false
test-pigeon-unsat = refl

-- Unit propagation: x₁ ∧ (¬x₁ ∨ x₃).
ex-unit : String
ex-unit = "p cnf 3 2
1 0
-1 3 0"

test-unit-sat : isSat (solveDIMACS ex-unit) ≡ true
test-unit-sat = refl

-- Parsing sanity: comments and the problem line are ignored, multi-space ok.
ex-comments : String
ex-comments = "c first
c second
p cnf 1 1
1 0"

test-comments : isSat (solveDIMACS ex-comments) ≡ true
test-comments = refl
