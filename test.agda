module test where

open import project

open import Data.Nat using (ℕ)
open import Data.Bool using (Bool; true; false)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.List using (List; []; _∷_)
open import Data.Product using (_×_; _,_; Σ; Σ-syntax)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

------------------------------------------------------------------------
-- Problem 1 : Formula
------------------------------------------------------------------------

-- Constructible: x₀ ∨ ¬ x₁.
ex1-formula : Formula
ex1-formula = Var 0 ∨F ¬ Var 1

-- ¬ binds tighter than ∧F.
p1-neg-and : ¬ Var 0 ∧F Var 1 ≡ (¬ Var 0) ∧F Var 1
p1-neg-and = refl

-- ∧F binds tighter than ∨F.
p1-and-or : Var 0 ∧F Var 1 ∨F Var 2 ≡ (Var 0 ∧F Var 1) ∨F Var 2
p1-and-or = refl

-- ∧F right-associative.
p1-and-right : Var 0 ∧F Var 1 ∧F Var 2 ≡ Var 0 ∧F (Var 1 ∧F Var 2)
p1-and-right = refl

------------------------------------------------------------------------
-- Problem 2 : NNF
------------------------------------------------------------------------

ex2-lit-pos : Literal
ex2-lit-pos = Pos 0

ex2-lit-neg : Literal
ex2-lit-neg = Neg 0

-- (x₀ ∨ ¬x₁) ∧ x₂ as an NNF.
ex2-nnf : NNF
ex2-nnf = (lit (Pos 0) ∨N lit (Neg 1)) ∧N lit (Pos 2)

p2-and-or : lit (Pos 0) ∧N lit (Pos 1) ∨N lit (Pos 2)
          ≡ (lit (Pos 0) ∧N lit (Pos 1)) ∨N lit (Pos 2)
p2-and-or = refl

------------------------------------------------------------------------
-- Problem 3 : toNNF
------------------------------------------------------------------------

p3-var : toNNF (Var 0) ≡ lit (Pos 0)
p3-var = refl

p3-neg-var : toNNF (¬ Var 0) ≡ lit (Neg 0)
p3-neg-var = refl

p3-double-neg : toNNF (¬ ¬ Var 0) ≡ lit (Pos 0)
p3-double-neg = refl

p3-triple-neg : toNNF (¬ ¬ ¬ Var 0) ≡ lit (Neg 0)
p3-triple-neg = refl

-- De Morgan: ¬(p ∧ q) ↦ ¬p ∨ ¬q.
p3-demorgan-and : toNNF (¬ (Var 0 ∧F Var 1)) ≡ lit (Neg 0) ∨N lit (Neg 1)
p3-demorgan-and = refl

-- De Morgan: ¬(p ∨ q) ↦ ¬p ∧ ¬q.
p3-demorgan-or : toNNF (¬ (Var 0 ∨F Var 1)) ≡ lit (Neg 0) ∧N lit (Neg 1)
p3-demorgan-or = refl

-- Mixed: ¬((¬p ∨ q) ∧ r) ↦ (p ∧ ¬q) ∨ ¬r.
p3-mixed : toNNF (¬ ((¬ Var 0 ∨F Var 1) ∧F Var 2))
         ≡ (lit (Pos 0) ∧N lit (Neg 1)) ∨N lit (Neg 2)
p3-mixed = refl

------------------------------------------------------------------------
-- Problem 4 : Assignment
------------------------------------------------------------------------

-- x₀=true, x₁=false, x₂=true.
env1 : Assignment
env1 = updateVar (updateVar (updateVar [] 0 true) 1 false) 2 true

p4-lookup-0 : lookupVar env1 0 ≡ just true
p4-lookup-0 = refl

p4-lookup-1 : lookupVar env1 1 ≡ just false
p4-lookup-1 = refl

p4-lookup-missing : lookupVar env1 3 ≡ nothing
p4-lookup-missing = refl

-- Updating an existing key replaces its value, preserves the rest.
env2 : Assignment
env2 = updateVar env1 1 true

p4-update : lookupVar env2 1 ≡ just true
p4-update = refl

p4-update-preserves : lookupVar env2 0 ≡ just true
p4-update-preserves = refl

------------------------------------------------------------------------
-- Problem 5 : eval
------------------------------------------------------------------------

p5-atom : eval env1 (Var 0) ≡ just true
p5-atom = refl

p5-atom-missing : eval env1 (Var 99) ≡ nothing
p5-atom-missing = refl

p5-neg : eval env1 (¬ Var 1) ≡ just true
p5-neg = refl

p5-and-tt : eval env1 (Var 0 ∧F Var 2) ≡ just true
p5-and-tt = refl

p5-and-tf : eval env1 (Var 0 ∧F Var 1) ≡ just false
p5-and-tf = refl

p5-or-tf : eval env1 (Var 0 ∨F Var 1) ≡ just true
p5-or-tf = refl

-- Strict: an undefined variable poisons the whole result.
p5-strict : eval env1 (Var 1 ∧F Var 99) ≡ nothing
p5-strict = refl

p5-mixed : eval env1 ((Var 0 ∧F ¬ Var 1) ∨F Var 2) ≡ just true
p5-mixed = refl

------------------------------------------------------------------------
-- Problem 6 : evalNNF
------------------------------------------------------------------------

p6-pos : evalNNF env1 (lit (Pos 0)) ≡ just true
p6-pos = refl

p6-neg : evalNNF env1 (lit (Neg 1)) ≡ just true
p6-neg = refl

p6-neg-undef : evalNNF env1 (lit (Neg 99)) ≡ nothing
p6-neg-undef = refl

p6-and : evalNNF env1 (lit (Pos 0) ∧N lit (Neg 1)) ≡ just true
p6-and = refl

-- Soundness of toNNF by example: eval and evalNNF∘toNNF agree.
p6-sound-atom : eval env1 (Var 0) ≡ evalNNF env1 (toNNF (Var 0))
p6-sound-atom = refl

p6-sound-double : eval env1 (¬ ¬ Var 0) ≡ evalNNF env1 (toNNF (¬ ¬ Var 0))
p6-sound-double = refl

p6-sound-demorgan :
    eval env1 (¬ (Var 0 ∧F Var 1)) ≡ evalNNF env1 (toNNF (¬ (Var 0 ∧F Var 1)))
p6-sound-demorgan = refl

p6-sound-mixed :
    eval env1 (¬ ((¬ Var 0 ∨F Var 1) ∧F Var 2))
  ≡ evalNNF env1 (toNNF (¬ ((¬ Var 0 ∨F Var 1) ∧F Var 2)))
p6-sound-mixed = refl

------------------------------------------------------------------------
-- Problem 7 : CNF
------------------------------------------------------------------------

ex7-single : CNF
ex7-single = oneDisj (oneLit (Pos 0))

-- Clause x₀ ∨ ¬x₁ ∨ x₂.
ex7-clause : Disjunct
ex7-clause = Pos 0 ∨D Neg 1 ∨D oneLit (Pos 2)

-- (x₀ ∨ ¬x₁) ∧ x₂.
ex7-cnf : CNF
ex7-cnf = (Pos 0 ∨D oneLit (Neg 1)) ∧C oneDisj (oneLit (Pos 2))

p7-∨D-right : Pos 0 ∨D Pos 1 ∨D oneLit (Pos 2)
            ≡ Pos 0 ∨D (Pos 1 ∨D oneLit (Pos 2))
p7-∨D-right = refl

------------------------------------------------------------------------
-- Problem 8 : evalCNF
------------------------------------------------------------------------

p8-single : evalCNF env1 ex7-single ≡ just true
p8-single = refl

-- Clause OR: ¬x₁ ∨ x₂ = T ∨ T = T.
p8-clause-tt : evalCNF env1 (oneDisj (Neg 1 ∨D oneLit (Pos 2))) ≡ just true
p8-clause-tt = refl

-- All-false clause makes the CNF false.
p8-clause-ff : evalCNF env1 (oneDisj (Neg 0 ∨D oneLit (Pos 1))) ≡ just false
p8-clause-ff = refl

p8-two-clauses : evalCNF env1 ex7-cnf ≡ just true
p8-two-clauses = refl

-- One false clause kills the conjunction.
ex8-false : CNF
ex8-false = (Neg 0 ∨D oneLit (Pos 1)) ∧C oneDisj (oneLit (Pos 2))

p8-falsified : evalCNF env1 ex8-false ≡ just false
p8-falsified = refl

p8-strict : evalCNF env1 (oneDisj (oneLit (Pos 99))) ≡ nothing
p8-strict = refl

-- Same Boolean function as a Formula and as a CNF agree.
p8-vs-eval : evalCNF env1 ex7-cnf ≡ eval env1 ((Var 0 ∨F ¬ Var 1) ∧F Var 2)
p8-vs-eval = refl

------------------------------------------------------------------------
-- Problem 9 : SAT solver
------------------------------------------------------------------------

-- solver returned a model AND that model satisfies the formula.
checkSat : CNF → Maybe (Maybe Bool)
checkSat φ = solveCNF φ >>= λ env → just (evalCNF env φ)

p9-ex7-sat : checkSat ex7-cnf ≡ just (just true)
p9-ex7-sat = refl

p9-ex8-sat : checkSat ex8-false ≡ just (just true)
p9-ex8-sat = refl

p9-single-sat : checkSat ex7-single ≡ just (just true)
p9-single-sat = refl

-- Unit propagation chain: x₀ ∧ (¬x₀ ∨ x₂).
ex9-unit : CNF
ex9-unit = oneLit (Pos 0) ∧C oneDisj (Neg 0 ∨D oneLit (Pos 2))

p9-unit-sat : checkSat ex9-unit ≡ just (just true)
p9-unit-sat = refl

-- Forces branching: (x₀ ∨ x₁) ∧ (¬x₀ ∨ x₁).
ex9-branch : CNF
ex9-branch = (Pos 0 ∨D oneLit (Pos 1)) ∧C oneDisj (Neg 0 ∨D oneLit (Pos 1))

p9-branch-sat : checkSat ex9-branch ≡ just (just true)
p9-branch-sat = refl

-- Trivial UNSAT: x₀ ∧ ¬x₀.
ex9-unsat : CNF
ex9-unsat = oneLit (Pos 0) ∧C oneDisj (oneLit (Neg 0))

p9-unsat : solveCNF ex9-unsat ≡ nothing
p9-unsat = refl

-- All four 2-variable clauses: every assignment falsifies one. UNSAT.
ex9-pigeon : CNF
ex9-pigeon = (Pos 0 ∨D oneLit (Pos 1)) ∧C
             (Pos 0 ∨D oneLit (Neg 1)) ∧C
             (Neg 0 ∨D oneLit (Pos 1)) ∧C
             oneDisj (Neg 0 ∨D oneLit (Neg 1))

p9-pigeon-unsat : solveCNF ex9-pigeon ≡ nothing
p9-pigeon-unsat = refl

isSat : {A : Set} → Maybe A → Bool
isSat (just _) = true
isSat nothing  = false

------------------------------------------------------------------------
-- Problem 10 : Correctness (proof-carrying solver)
------------------------------------------------------------------------

-- The deliverable is the TYPE of solveSAT: on success it returns the model
-- together with a proof evalCNF env φ ≡ just true, so soundness is manifest.
-- These tests just confirm it agrees with solveCNF on sat/unsat.

p10-sat-ex7  : isSat (solveSAT ex7-cnf)   ≡ true
p10-sat-ex7  = refl

p10-sat-unit : isSat (solveSAT ex9-unit)  ≡ true
p10-sat-unit = refl

p10-unsat    : isSat (solveSAT ex9-unsat) ≡ false
p10-unsat    = refl

p10-pigeon   : isSat (solveSAT ex9-pigeon) ≡ false
p10-pigeon   = refl

-- The proof component can be projected and is, definitionally, the evaluation.
-- (Extracting the witness from solveSAT on a known-SAT instance typechecks.)
p10-proof-shape : Maybe (Σ[ env ∈ Assignment ] evalCNF env ex7-cnf ≡ just true)
p10-proof-shape = solveSAT ex7-cnf

------------------------------------------------------------------------
-- Problem 11 : Tseytin (equisatisfiable CNF)
------------------------------------------------------------------------

-- A satisfiable NNF stays satisfiable after Tseytin.
ex11-sat : NNF
ex11-sat = (lit (Pos 0) ∨N lit (Neg 1)) ∧N lit (Pos 2)

p11-sat : isSat (solveCNF (toCNF ex11-sat)) ≡ true
p11-sat = refl

-- An unsatisfiable NNF (x₀ ∧ ¬x₀) stays unsatisfiable after Tseytin.
ex11-unsat : NNF
ex11-unsat = lit (Pos 0) ∧N lit (Neg 0)

p11-unsat : isSat (solveCNF (toCNF ex11-unsat)) ≡ false
p11-unsat = refl

-- A single literal: satisfiable.
p11-single-sat : isSat (solveCNF (toCNF (lit (Pos 0)))) ≡ true
p11-single-sat = refl

-- (x₀ ∨ x₁) ∧ (¬x₀ ∧ ¬x₁): unsatisfiable.
ex11-unsat2 : NNF
ex11-unsat2 = (lit (Pos 0) ∨N lit (Pos 1)) ∧N (lit (Neg 0) ∧N lit (Neg 1))

p11-unsat2 : isSat (solveCNF (toCNF ex11-unsat2)) ≡ false
p11-unsat2 = refl

-- A larger satisfiable NNF.
ex11-sat2 : NNF
ex11-sat2 = ((lit (Pos 0) ∧N lit (Pos 1)) ∨N (lit (Neg 2) ∧N lit (Pos 3)))
          ∧N (lit (Pos 4) ∨N lit (Neg 0))
p11-sat2 : isSat (solveCNF (toCNF ex11-sat2)) ≡ true
p11-sat2 = refl

------------------------------------------------------------------------
-- Problem 12 : SAT solver for arbitrary formulas
------------------------------------------------------------------------

-- A satisfiable formula: (x₀ ∧ ¬x₁) ∨ x₂.
ex12-sat : Formula
ex12-sat = (Var 0 ∧F ¬ Var 1) ∨F Var 2

p12-sat : isSat (solveFormula ex12-sat) ≡ true
p12-sat = refl

-- Unsatisfiable: x₀ ∧ ¬x₀.
ex12-unsat : Formula
ex12-unsat = Var 0 ∧F ¬ Var 0

p12-unsat : isSat (solveFormula ex12-unsat) ≡ false
p12-unsat = refl

-- A formula whose only models need the right polarity:
-- (x₀ ∨ x₁) ∧ ¬x₀  forces x₁ = true.
ex12-forced : Formula
ex12-forced = (Var 0 ∨F Var 1) ∧F ¬ Var 0

p12-forced : isSat (solveFormula ex12-forced) ≡ true
p12-forced = refl

-- The verified version: type guarantees eval env φ ≡ just true on success.
p12-verified-sat : isSat (solveFormulaSAT ex12-sat) ≡ true
p12-verified-sat = refl

p12-verified-unsat : isSat (solveFormulaSAT ex12-unsat) ≡ false
p12-verified-unsat = refl
