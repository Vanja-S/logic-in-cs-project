module project where

open import Data.Nat using (ℕ; zero; suc; pred; _≟_; _+_; _⊔_)
open import Data.Bool
  using (Bool; true; false; not)
  renaming (_∧_ to _∧ᵇ_; _∨_ to _∨ᵇ_)

open import Data.Maybe using (Maybe; just; nothing)
open import Data.List using (List; []; _∷_; _++_; length)
open import Data.Product using (_×_; _,_; proj₁; proj₂; Σ; Σ-syntax)

open import Relation.Nullary
  using (Dec; yes; no)

open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; cong)

------------------------------------------------------------------------
-- Maybe monad helper
------------------------------------------------------------------------

_>>=_ : {A B : Set} → Maybe A → (A → Maybe B) → Maybe B
nothing >>= _ = nothing
just x  >>= f = f x

------------------------------------------------------------------------
-- Problem 1 : Formula
------------------------------------------------------------------------

infixr 6 _∧F_
infixr 5 _∨F_

data Formula : Set where
  Var  : ℕ → Formula
  ¬_   : Formula → Formula
  _∧F_ : Formula → Formula → Formula
  _∨F_ : Formula → Formula → Formula

------------------------------------------------------------------------
-- Problem 2 : NNF
------------------------------------------------------------------------

data Literal : Set where
  Pos : ℕ → Literal
  Neg : ℕ → Literal

infixr 6 _∧N_
infixr 5 _∨N_

data NNF : Set where
  lit  : Literal → NNF
  _∧N_ : NNF → NNF → NNF
  _∨N_ : NNF → NNF → NNF

------------------------------------------------------------------------
-- Problem 3 : Convert to NNF
------------------------------------------------------------------------

pushNeg : Formula → NNF
toNNF   : Formula → NNF

pushNeg (Var n)     = lit (Neg n)
pushNeg (¬ φ)       = toNNF φ
pushNeg (φ ∧F ψ)    = pushNeg φ ∨N pushNeg ψ
pushNeg (φ ∨F ψ)    = pushNeg φ ∧N pushNeg ψ

toNNF (Var n)       = lit (Pos n)
toNNF (¬ φ)         = pushNeg φ
toNNF (φ ∧F ψ)      = toNNF φ ∧N toNNF ψ
toNNF (φ ∨F ψ)      = toNNF φ ∨N toNNF ψ

------------------------------------------------------------------------
-- Problem 4 : Assignments
------------------------------------------------------------------------

Assignment : Set
Assignment = List (ℕ × Bool)

lookupVar : Assignment → ℕ → Maybe Bool
lookupVar [] n = nothing
lookupVar ((k , v) ∷ xs) n with k ≟ n
... | yes refl = just v
... | no _     = lookupVar xs n

updateVar : Assignment → ℕ → Bool → Assignment
updateVar [] n b = (n , b) ∷ []
updateVar ((k , v) ∷ xs) n b with k ≟ n
... | yes refl = (k , b) ∷ xs
... | no _     = (k , v) ∷ updateVar xs n b

------------------------------------------------------------------------
-- Problem 5 : Evaluate formulas
------------------------------------------------------------------------

eval : Assignment → Formula → Maybe Bool
eval env (Var n) =
  lookupVar env n

eval env (¬ φ) =
  eval env φ >>= λ b →
  just (not b)

eval env (φ ∧F ψ) =
  eval env φ >>= λ b₁ →
  eval env ψ >>= λ b₂ →
  just (b₁ ∧ᵇ b₂)

eval env (φ ∨F ψ) =
  eval env φ >>= λ b₁ →
  eval env ψ >>= λ b₂ →
  just (b₁ ∨ᵇ b₂)

------------------------------------------------------------------------
-- Problem 6 : Evaluate NNF
------------------------------------------------------------------------

evalLit : Assignment → Literal → Maybe Bool
evalLit env (Pos n) =
  lookupVar env n

evalLit env (Neg n) =
  lookupVar env n >>= λ b →
  just (not b)

evalNNF : Assignment → NNF → Maybe Bool
evalNNF env (lit l) =
  evalLit env l

evalNNF env (φ ∧N ψ) =
  evalNNF env φ >>= λ b₁ →
  evalNNF env ψ >>= λ b₂ →
  just (b₁ ∧ᵇ b₂)

evalNNF env (φ ∨N ψ) =
  evalNNF env φ >>= λ b₁ →
  evalNNF env ψ >>= λ b₂ →
  just (b₁ ∨ᵇ b₂)

------------------------------------------------------------------------
-- Problem 7 : CNF
------------------------------------------------------------------------

infixr 5 _∨D_
infixr 6 _∧C_

data Disjunct : Set where
  oneLit : Literal → Disjunct
  _∨D_   : Literal → Disjunct → Disjunct

data CNF : Set where
  oneDisj : Disjunct → CNF
  _∧C_    : Disjunct → CNF → CNF

------------------------------------------------------------------------
-- Problem 8 : Evaluate CNF
------------------------------------------------------------------------

evalDisjunct : Assignment → Disjunct → Maybe Bool
evalDisjunct env (oneLit l) =
  evalLit env l

evalDisjunct env (l ∨D d) =
  evalLit env l >>= λ b₁ →
  evalDisjunct env d >>= λ b₂ →
  just (b₁ ∨ᵇ b₂)

evalCNF : Assignment → CNF → Maybe Bool
evalCNF env (oneDisj d) =
  evalDisjunct env d

evalCNF env (d ∧C c) =
  evalDisjunct env d >>= λ b₁ →
  evalCNF env c >>= λ b₂ →
  just (b₁ ∧ᵇ b₂)

------------------------------------------------------------------------
-- Problem 9 : SAT solver (DPLL)
------------------------------------------------------------------------

-- Working representation. The grammar types Disjunct/CNF are non-empty by
-- construction, but DPLL needs an empty clause (UNSAT) and an empty formula
-- (SAT), so we run the algorithm on plain lists.

Clause : Set
Clause = List Literal

CNFlist : Set
CNFlist = List Clause

litVar : Literal → ℕ
litVar (Pos n) = n
litVar (Neg n) = n

negLit : Literal → Literal
negLit (Pos n) = Neg n
negLit (Neg n) = Pos n

litEq : Literal → Literal → Bool
litEq (Pos n) (Pos m) with n ≟ m
... | yes _ = true
... | no  _ = false
litEq (Neg n) (Neg m) with n ≟ m
... | yes _ = true
... | no  _ = false
litEq _ _ = false

disjToList : Disjunct → Clause
disjToList (oneLit l) = l ∷ []
disjToList (l ∨D d)   = l ∷ disjToList d

cnfToList : CNF → CNFlist
cnfToList (oneDisj d) = disjToList d ∷ []
cnfToList (d ∧C c)    = disjToList d ∷ cnfToList c

-- Delete every occurrence of l from a clause.
removeLit : Literal → Clause → Clause
removeLit l []       = []
removeLit l (x ∷ xs) with litEq l x
... | true  = removeLit l xs
... | false = x ∷ removeLit l xs

clauseHas : Literal → Clause → Bool
clauseHas l []       = false
clauseHas l (x ∷ xs) with litEq l x
... | true  = true
... | false = clauseHas l xs

-- Assume l is true: drop satisfied clauses, delete falsified literals.
simplify : Literal → CNFlist → CNFlist
simplify l []       = []
simplify l (c ∷ cs) with clauseHas l c
... | true  = simplify l cs
... | false = removeLit (negLit l) c ∷ simplify l cs

hasEmpty : CNFlist → Bool
hasEmpty []        = false
hasEmpty ([] ∷ _)  = true
hasEmpty (_ ∷ cs)  = hasEmpty cs

findUnit : CNFlist → Maybe Literal
findUnit []              = nothing
findUnit ((l ∷ []) ∷ _)  = just l
findUnit (_ ∷ cs)        = findUnit cs

chooseLit : CNFlist → Maybe Literal
chooseLit []             = nothing
chooseLit ([] ∷ cs)      = chooseLit cs
chooseLit ((l ∷ _) ∷ _)  = just l

assignLit : Literal → Assignment → Assignment
assignLit (Pos n) env = updateVar env n true
assignLit (Neg n) env = updateVar env n false

-- Total literal count: a sound fuel bound, since each recursive call removes
-- at least the chosen literal.
cnfSize : CNFlist → ℕ
cnfSize []       = 0
cnfSize (c ∷ cs) = length c + cnfSize cs

-- Unit propagation + branching with backtracking.
dpll : ℕ → Assignment → CNFlist → Maybe Assignment
dpll _        env []          = just env       -- SAT: must precede the fuel case
dpll zero     _   _           = nothing        -- fuel exhausted (unreachable)
dpll (suc fuel) env cs with hasEmpty cs
... | true  = nothing                          -- UNSAT: an empty clause
... | false with findUnit cs
...   | just l  = dpll fuel (assignLit l env) (simplify l cs)
...   | nothing with chooseLit cs
...     | nothing = just env                    -- unreachable: non-empty, no empty clause
...     | just l with dpll fuel (assignLit l env) (simplify l cs)
...       | just env′ = just env′               -- l = true branch succeeded
...       | nothing   = dpll fuel (assignLit (negLit l) env) (simplify (negLit l) cs)

-- Variables of the original CNF, for completing a partial model.
disjVars : Disjunct → List ℕ
disjVars (oneLit l) = litVar l ∷ []
disjVars (l ∨D d)   = litVar l ∷ disjVars d

cnfVars : CNF → List ℕ
cnfVars (oneDisj d) = disjVars d
cnfVars (d ∧C c)    = disjVars d ++ cnfVars c

-- Default any variable DPLL left unassigned (it was in a satisfied clause).
complete : List ℕ → Assignment → Assignment
complete []       env = env
complete (n ∷ ns) env with lookupVar env n
... | just _  = complete ns env
... | nothing = complete ns (updateVar env n false)

solveCNF : CNF → Maybe Assignment
solveCNF φ with dpll (cnfSize (cnfToList φ)) [] (cnfToList φ)
... | nothing  = nothing
... | just env = just (complete (cnfVars φ) env)

------------------------------------------------------------------------
-- Problem 10 : Correctness of the SAT solver
------------------------------------------------------------------------

-- The output type of solveCNF (Maybe Assignment) does not by itself witness
-- correctness. We make soundness obvious from the type: solveSAT returns, on
-- success, the assignment paired with a proof that it satisfies the formula.
-- The candidate from solveCNF is checked by an actual evaluation, so the proof
-- is constructed, not assumed.
--
-- This establishes soundness ("every returned model is genuine"). Completeness
-- ("nothing ⇒ no model exists") is the harder direction and is not claimed.

checkTrue : (x : Maybe Bool) → Dec (x ≡ just true)
checkTrue (just true)  = yes refl
checkTrue (just false) = no (λ ())
checkTrue nothing      = no (λ ())

solveSAT : (φ : CNF) → Maybe (Σ[ env ∈ Assignment ] evalCNF env φ ≡ just true)
solveSAT φ with solveCNF φ
... | nothing  = nothing
... | just env with checkTrue (evalCNF env φ)
...   | yes p = just (env , p)
...   | no  _ = nothing

------------------------------------------------------------------------
-- Problem 11 : NNF → equisatisfiable CNF (Tseytin transformation)
------------------------------------------------------------------------

-- Tseytin introduces a fresh variable x for each internal node and adds
-- clauses encoding  x ↔ (subformula).  The result is equisatisfiable (not
-- equivalent: it uses new variables) and linear in the size of the input,
-- unlike naive distribution which can blow up exponentially.

maxNNF : NNF → ℕ
maxNNF (lit (Pos n)) = n
maxNNF (lit (Neg n)) = n
maxNNF (φ ∧N ψ)      = maxNNF φ ⊔ maxNNF ψ
maxNNF (φ ∨N ψ)      = maxNNF φ ⊔ maxNNF ψ

-- tseytin g φ = (r , clauses , g′) where r is the literal representing φ,
-- clauses define every fresh variable introduced, and g′ is the next fresh
-- index. Leaves represent themselves, so no fresh variable is spent on them.
-- Recursion is on the NNF structure, so it terminates without fuel; g only
-- grows and never collides with original variables (it starts above maxNNF).
tseytin : ℕ → NNF → (Literal × CNFlist × ℕ)
tseytin g (lit l) = (l , [] , g)
tseytin g (φ ∧N ψ) =
  let (rφ , cφ , g₁) = tseytin g  φ
      (rψ , cψ , g₂) = tseytin g₁ ψ
      x  = g₂
      -- x ↔ (rφ ∧ rψ): (¬x ∨ rφ) ∧ (¬x ∨ rψ) ∧ (x ∨ ¬rφ ∨ ¬rψ)
      defs = (Neg x ∷ rφ ∷ []) ∷
             (Neg x ∷ rψ ∷ []) ∷
             (Pos x ∷ negLit rφ ∷ negLit rψ ∷ []) ∷ []
  in (Pos x , defs ++ cφ ++ cψ , suc g₂)
tseytin g (φ ∨N ψ) =
  let (rφ , cφ , g₁) = tseytin g  φ
      (rψ , cψ , g₂) = tseytin g₁ ψ
      x  = g₂
      -- x ↔ (rφ ∨ rψ): (¬x ∨ rφ ∨ rψ) ∧ (x ∨ ¬rφ) ∧ (x ∨ ¬rψ)
      defs = (Neg x ∷ rφ ∷ rψ ∷ []) ∷
             (Pos x ∷ negLit rφ ∷ []) ∷
             (Pos x ∷ negLit rψ ∷ []) ∷ []
  in (Pos x , defs ++ cφ ++ cψ , suc g₂)

tseytinList : NNF → CNFlist
tseytinList φ =
  let (r , cs , _) = tseytin (suc (maxNNF φ)) φ
  in (r ∷ []) ∷ cs       -- assert the root literal is true

-- Rebuild a grammar CNF from a list. The default branches are unreachable for
-- Tseytin output: every clause it builds is non-empty and there is always the
-- root clause, so the list and each clause are non-empty.
listToDisjunct : Clause → Disjunct
listToDisjunct (l ∷ []) = oneLit l
listToDisjunct (l ∷ ls) = l ∨D listToDisjunct ls
listToDisjunct []       = oneLit (Pos 0)

listToCNF : CNFlist → CNF
listToCNF (c ∷ []) = oneDisj (listToDisjunct c)
listToCNF (c ∷ cs) = listToDisjunct c ∧C listToCNF cs
listToCNF []       = oneDisj (oneLit (Pos 0))

toCNF : NNF → CNF
toCNF φ = listToCNF (tseytinList φ)

------------------------------------------------------------------------
-- Problem 12 : SAT solver for arbitrary formulas
------------------------------------------------------------------------

-- Compose the pipeline: Formula → NNF → equisatisfiable CNF → DPLL. The model
-- returned assigns the original variables (Tseytin keeps leaf literals) plus
-- the fresh auxiliary variables; eval on the original formula ignores the
-- latter.

solveFormula : Formula → Maybe Assignment
solveFormula φ = solveCNF (toCNF (toNNF φ))

-- Verified version: the returned model is proven to satisfy the formula.
solveFormulaSAT : (φ : Formula) → Maybe (Σ[ env ∈ Assignment ] eval env φ ≡ just true)
solveFormulaSAT φ with solveFormula φ
... | nothing  = nothing
... | just env with checkTrue (eval env φ)
...   | yes p = just (env , p)
...   | no  _ = nothing
