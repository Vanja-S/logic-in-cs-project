module project where

open import Data.Nat using (ℕ; zero; suc; _+_; _≡ᵇ_)
open import Data.Nat.Properties renaming (_≟_ to _≟ℕ_)
open import Data.Bool using (Bool; true; false; not) renaming (_∧_ to _∧ᵇ_; _∨_ to _∨ᵇ_)
open import Data.List using (List; []; _∷_; length; _++_)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Maybe using (Maybe; just; nothing)
open import Relation.Binary using (DecidableEquality)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary using (Dec; yes; no)

----- Problem 1 -----

infix  50 ¬_
infixr 40 _∧_
infixr 30 _∨_

data Formula : Set where
  Var : ℕ → Formula
  ¬_  : Formula → Formula
  _∧_ : Formula → Formula → Formula
  _∨_ : Formula → Formula → Formula

----- Problem 2 -----

infixr 40 _∧ₙ_
infixr 30 _∨ₙ_

data Literal : Set where
  pos : ℕ → Literal
  neg : ℕ → Literal

data NNF : Set where
  lit  : Literal → NNF
  _∧ₙ_ : NNF → NNF → NNF
  _∨ₙ_ : NNF → NNF → NNF

----- Problem 3 -----

mutual
  to-nnf : Formula → NNF
  to-nnf (Var n)   = lit (pos n)
  to-nnf (¬ φ)     = to-nnf-neg φ
  to-nnf (φ ∧ ψ)   = to-nnf φ ∧ₙ to-nnf ψ
  to-nnf (φ ∨ ψ)   = to-nnf φ ∨ₙ to-nnf ψ

  to-nnf-neg : Formula → NNF
  to-nnf-neg (Var n) = lit (neg n)
  to-nnf-neg (¬ φ)   = to-nnf φ
  to-nnf-neg (φ ∧ ψ) = to-nnf-neg φ ∨ₙ to-nnf-neg ψ
  to-nnf-neg (φ ∨ ψ) = to-nnf-neg φ ∧ₙ to-nnf-neg ψ

----- Problem 4 -----

module Assoc (K : Set) (_≟_ : DecidableEquality K) (V : Set) where

  Assoc : Set
  Assoc = List (K × V)

  infix 4 _∈_
  data _∈_ : K → Assoc → Set where
    ∈-here  : ∀ {k v kvs}      → k ∈ ((k , v) ∷ kvs)
    ∈-there : ∀ {k kv kvs}     → k ∈ kvs → k ∈ (kv ∷ kvs)

  -- Proof-carrying lookup: with a proof of membership you can extract a value.
  lookup-∈ : ∀ {k kvs} → k ∈ kvs → V
  lookup-∈ (∈-here {v = v}) = v
  lookup-∈ (∈-there p)      = lookup-∈ p

  _∈?_ : (k : K) (kvs : Assoc) → Dec (k ∈ kvs)
  k ∈? [] = no λ ()
  k ∈? ((k′ , v) ∷ kvs) with k ≟ k′
  ... | yes refl = yes ∈-here
  ... | no  k≢k′ with k ∈? kvs
  ...    | yes p  = yes (∈-there p)
  ...    | no  ¬p = no λ { ∈-here       → k≢k′ refl
                          ; (∈-there q) → ¬p q }

  -- Partial lookup; what the evaluators will actually use.
  infixl 6 _‼_
  _‼_ : Assoc → K → Maybe V
  []               ‼ k = nothing
  ((k′ , v) ∷ kvs) ‼ k with k ≟ k′
  ... | yes _ = just v
  ... | no  _ = kvs ‼ k

  -- Insert if absent, replace first match if present.
  infixl 6 _[_]≔_
  _[_]≔_ : Assoc → K → V → Assoc
  []               [ k ]≔ v = (k , v) ∷ []
  ((k′ , v′) ∷ kvs) [ k ]≔ v with k ≟ k′
  ... | yes _ = (k , v) ∷ kvs
  ... | no  _ = (k′ , v′) ∷ (kvs [ k ]≔ v)

open Assoc ℕ _≟ℕ_ Bool public

Assignment : Set
Assignment = Assoc

----- Problem 5 -----

eval : Assignment → Formula → Maybe Bool
eval ρ (Var n)   = ρ ‼ n
eval ρ (¬ φ)     with eval ρ φ
... | just b  = just (not b)
... | nothing = nothing
eval ρ (φ ∧ ψ)   with eval ρ φ | eval ρ ψ
... | just a | just b = just (a ∧ᵇ b)
... | _      | _      = nothing
eval ρ (φ ∨ ψ)   with eval ρ φ | eval ρ ψ
... | just a | just b = just (a ∨ᵇ b)
... | _      | _      = nothing

----- Problem 6 -----

eval-lit : Assignment → Literal → Maybe Bool
eval-lit ρ (pos n) = ρ ‼ n
eval-lit ρ (neg n) with ρ ‼ n
... | just b  = just (not b)
... | nothing = nothing

eval-nnf : Assignment → NNF → Maybe Bool
eval-nnf ρ (lit ℓ)  = eval-lit ρ ℓ
eval-nnf ρ (φ ∧ₙ ψ) with eval-nnf ρ φ | eval-nnf ρ ψ
... | just a | just b = just (a ∧ᵇ b)
... | _      | _      = nothing
eval-nnf ρ (φ ∨ₙ ψ) with eval-nnf ρ φ | eval-nnf ρ ψ
... | just a | just b = just (a ∨ᵇ b)
... | _      | _      = nothing

----- Problem 7 -----

-- Note: the PDF's grammar for CNF has a typo (top-level "∨" with no base case).
-- We implement the standard CNF grammar:  CNF → Disjunct | Disjunct ∧ CNF.
-- "Literal" is the same type defined for Problem 2 and is reused here.

infixr 50 _∨ᵈ_
infixr 40 _∧ᶜ_

data Disjunct : Set where
  d-lit : Literal → Disjunct
  _∨ᵈ_  : Literal → Disjunct → Disjunct

data CNF : Set where
  c-disj : Disjunct → CNF
  _∧ᶜ_   : Disjunct → CNF → CNF

----- Problem 8 -----

eval-disj : Assignment → Disjunct → Maybe Bool
eval-disj ρ (d-lit ℓ) = eval-lit ρ ℓ
eval-disj ρ (ℓ ∨ᵈ d)  with eval-lit ρ ℓ | eval-disj ρ d
... | just a | just b = just (a ∨ᵇ b)
... | _      | _      = nothing

eval-cnf : Assignment → CNF → Maybe Bool
eval-cnf ρ (c-disj d) = eval-disj ρ d
eval-cnf ρ (d ∧ᶜ c)   with eval-disj ρ d | eval-cnf ρ c
... | just a | just b = just (a ∧ᵇ b)
... | _      | _      = nothing

----- Problem 9 -----

-- Working representation for DPLL: ordinary lists so that empty clauses
-- (UNSAT signal) and an empty CNF (SAT signal) are expressible — the
-- grammar types Disjunct/CNF require at least one element at each layer.

Clause : Set
Clause = List Literal

CNF-list : Set
CNF-list = List Clause

-- ----- Literal helpers -----

lit-var : Literal → ℕ
lit-var (pos n) = n
lit-var (neg n) = n

lit-neg : Literal → Literal
lit-neg (pos n) = neg n
lit-neg (neg n) = pos n

lit-eq : Literal → Literal → Bool
lit-eq (pos n) (pos m) = n ≡ᵇ m
lit-eq (neg n) (neg m) = n ≡ᵇ m
lit-eq (pos _) (neg _) = false
lit-eq (neg _) (pos _) = false

-- ----- CNF → CNF-list -----

disj→list : Disjunct → Clause
disj→list (d-lit ℓ) = ℓ ∷ []
disj→list (ℓ ∨ᵈ d)  = ℓ ∷ disj→list d

cnf→list : CNF → CNF-list
cnf→list (c-disj d) = disj→list d ∷ []
cnf→list (d ∧ᶜ c)   = disj→list d ∷ cnf→list c

-- ----- Variables appearing in a CNF (for completion) -----

disj-vars : Disjunct → List ℕ
disj-vars (d-lit ℓ) = lit-var ℓ ∷ []
disj-vars (ℓ ∨ᵈ d)  = lit-var ℓ ∷ disj-vars d

cnf-vars : CNF → List ℕ
cnf-vars (c-disj d) = disj-vars d
cnf-vars (d ∧ᶜ c)   = disj-vars d ++ cnf-vars c

-- ----- Simplification under "ℓ is true" -----

clause-has : Literal → Clause → Bool
clause-has ℓ []         = false
clause-has ℓ (ℓ′ ∷ rest) with lit-eq ℓ ℓ′
... | true  = true
... | false = clause-has ℓ rest

remove-lit : Literal → Clause → Clause
remove-lit ℓ []         = []
remove-lit ℓ (ℓ′ ∷ rest) with lit-eq ℓ ℓ′
... | true  = remove-lit ℓ rest
... | false = ℓ′ ∷ remove-lit ℓ rest

-- Assuming ℓ is true:
--   - drop any clause containing ℓ (satisfied)
--   - from the rest, delete every (lit-neg ℓ) (falsified literals)
simplify-cnf : Literal → CNF-list → CNF-list
simplify-cnf ℓ []       = []
simplify-cnf ℓ (c ∷ cs) with clause-has ℓ c
... | true  = simplify-cnf ℓ cs
... | false = remove-lit (lit-neg ℓ) c ∷ simplify-cnf ℓ cs

-- ----- Scans -----

has-empty-clause : CNF-list → Bool
has-empty-clause []         = false
has-empty-clause ([] ∷ _)   = true
has-empty-clause (_ ∷ cs)   = has-empty-clause cs

find-unit : CNF-list → Maybe Literal
find-unit []                 = nothing
find-unit ((ℓ ∷ []) ∷ _)     = just ℓ
find-unit (_ ∷ cs)           = find-unit cs

pick-lit : CNF-list → Maybe Literal
pick-lit []                  = nothing
pick-lit ([] ∷ cs)           = pick-lit cs
pick-lit ((ℓ ∷ _) ∷ _)       = just ℓ

-- ----- Record a literal as "true" in the assignment -----

assign-lit : Literal → Assignment → Assignment
assign-lit (pos n) ρ = ρ [ n ]≔ true
assign-lit (neg n) ρ = ρ [ n ]≔ false

-- ----- Fuel: total literal count is a sound bound on recursion depth -----

cnf-size : CNF-list → ℕ
cnf-size []       = 0
cnf-size (c ∷ cs) = length c + cnf-size cs

-- ----- DPLL: unit propagation + branching with backtracking -----

dpll : ℕ → Assignment → CNF-list → Maybe Assignment
dpll _       ρ []  = just ρ                  -- SAT: no clauses (check before fuel)
dpll zero    _ _   = nothing                 -- fuel exhausted (defensive)
dpll (suc n) ρ φ@(_ ∷ _) with has-empty-clause φ
... | true  = nothing                        -- UNSAT: empty clause
... | false with find-unit φ
...   | just ℓ  = dpll n (assign-lit ℓ ρ) (simplify-cnf ℓ φ)
...   | nothing with pick-lit φ
...     | nothing = just ρ                   -- unreachable: φ non-empty, no empty clauses
...     | just ℓ with dpll n (assign-lit ℓ ρ) (simplify-cnf ℓ φ)
...       | just ρ′ = just ρ′
...       | nothing = dpll n (assign-lit (lit-neg ℓ) ρ) (simplify-cnf (lit-neg ℓ) φ)

-- ----- Completion: fill in unassigned variables (defaulting to false) -----

complete : List ℕ → Assignment → Assignment
complete []       ρ = ρ
complete (n ∷ ns) ρ with n ∈? ρ
... | yes _ = complete ns ρ
... | no  _ = complete ns (ρ [ n ]≔ false)

-- ----- Top-level entry point -----

solve-cnf : CNF → Maybe Assignment
solve-cnf φ with dpll (cnf-size (cnf→list φ)) [] (cnf→list φ)
... | nothing = nothing
... | just ρ  = just (complete (cnf-vars φ) ρ)

----- Problem 10 -----
