module project where

open import Data.Nat using (ℕ; zero; suc; pred; _≟_)
open import Data.Bool
  using (Bool; true; false; not)
  renaming (_∧_ to _∧ᵇ_; _∨_ to _∨ᵇ_)

open import Data.Maybe using (Maybe; just; nothing)
open import Data.List using (List; []; _∷_)
open import Data.Product using (_×_; _,_; proj₁; proj₂)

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
