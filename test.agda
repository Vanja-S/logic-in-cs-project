module test where

open import project
open import Data.Nat using (ℕ)
open import Data.Bool using (Bool; true; false)
open import Data.Maybe using (Maybe; just; nothing) renaming (map to maybe-map)
open import Data.List using (List; []; _∷_)
open import Data.Product using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

----- Tests for Problem 1 -----

-- A simple example: x₀ ∨ ¬ x₁
ex₁-P1 : Formula
ex₁-P1 = Var 0 ∨ ¬ Var 1

-- A nested example: (x₀ ∧ ¬ x₁) ∨ (x₂ ∧ x₃)
ex₂-P1 : Formula
ex₂-P1 = (Var 0 ∧ ¬ Var 1) ∨ (Var 2 ∧ Var 3)

-- Negation binds tighter than ∧.
parse-neg-and : ¬ Var 0 ∧ Var 1 ≡ (¬ Var 0) ∧ Var 1
parse-neg-and = refl

-- ∧ binds tighter than ∨.
parse-and-or : Var 0 ∧ Var 1 ∨ Var 2 ≡ (Var 0 ∧ Var 1) ∨ Var 2
parse-and-or = refl

-- ∧ is right-associative.
parse-and-right : Var 0 ∧ Var 1 ∧ Var 2 ≡ Var 0 ∧ (Var 1 ∧ Var 2)
parse-and-right = refl

-- ∨ is right-associative.
parse-or-right : Var 0 ∨ Var 1 ∨ Var 2 ≡ Var 0 ∨ (Var 1 ∨ Var 2)
parse-or-right = refl

----- Tests for Problem 2 -----

-- A literal is either a positive or negative atom.
lit-pos-P2 : Literal
lit-pos-P2 = pos 0

lit-neg-P2 : Literal
lit-neg-P2 = neg 0

-- An NNF representing (x₀ ∨ ¬ x₁) ∧ x₂.
ex₁-P2 : NNF
ex₁-P2 = (lit (pos 0) ∨ₙ lit (neg 1)) ∧ₙ lit (pos 2)

-- ∧ₙ binds tighter than ∨ₙ.
parse-andn-orn : lit (pos 0) ∧ₙ lit (pos 1) ∨ₙ lit (pos 2)
              ≡ (lit (pos 0) ∧ₙ lit (pos 1)) ∨ₙ lit (pos 2)
parse-andn-orn = refl

----- Tests for Problem 3 -----

-- Atom is unchanged.
nnf-var : to-nnf (Var 0) ≡ lit (pos 0)
nnf-var = refl

-- Negation of an atom becomes a negative literal.
nnf-neg-var : to-nnf (¬ Var 0) ≡ lit (neg 0)
nnf-neg-var = refl

-- Double negation is eliminated.
nnf-dbl-neg : to-nnf (¬ ¬ Var 0) ≡ lit (pos 0)
nnf-dbl-neg = refl

-- Triple negation: one ¬ should remain.
nnf-triple-neg : to-nnf (¬ ¬ ¬ Var 0) ≡ lit (neg 0)
nnf-triple-neg = refl

-- De Morgan for ∧: ¬(p ∧ q) ↦ ¬p ∨ ¬q.
nnf-demorgan-∧ : to-nnf (¬ (Var 0 ∧ Var 1))
              ≡ lit (neg 0) ∨ₙ lit (neg 1)
nnf-demorgan-∧ = refl

-- De Morgan for ∨: ¬(p ∨ q) ↦ ¬p ∧ ¬q.
nnf-demorgan-∨ : to-nnf (¬ (Var 0 ∨ Var 1))
              ≡ lit (neg 0) ∧ₙ lit (neg 1)
nnf-demorgan-∨ = refl

-- Mixed: ¬((¬p ∨ q) ∧ r) ↦ (p ∧ ¬q) ∨ ¬r.
nnf-mixed : to-nnf (¬ ((¬ Var 0 ∨ Var 1) ∧ Var 2))
         ≡ (lit (pos 0) ∧ₙ lit (neg 1)) ∨ₙ lit (neg 2)
nnf-mixed = refl

-- Pass-through on a formula already in NNF shape.
nnf-passthrough : to-nnf ((Var 0 ∧ ¬ Var 1) ∨ Var 2)
               ≡ (lit (pos 0) ∧ₙ lit (neg 1)) ∨ₙ lit (pos 2)
nnf-passthrough = refl

----- Tests for Problem 4 -----

-- Build an assignment: x₀=true, x₁=false, x₂=true.
ex₁-P4 : Assignment
ex₁-P4 = [] [ 0 ]≔ true [ 1 ]≔ false [ 2 ]≔ true

lookup-P4-0 : (ex₁-P4 ‼ 0) ≡ just true
lookup-P4-0 = refl

lookup-P4-1 : (ex₁-P4 ‼ 1) ≡ just false
lookup-P4-1 = refl

lookup-P4-2 : (ex₁-P4 ‼ 2) ≡ just true
lookup-P4-2 = refl

-- A key not in the map returns nothing.
lookup-P4-missing : (ex₁-P4 ‼ 3) ≡ nothing
lookup-P4-missing = refl

-- Updating an existing key replaces its value.
ex₂-P4 : Assignment
ex₂-P4 = ex₁-P4 [ 1 ]≔ true

update-P4 : (ex₂-P4 ‼ 1) ≡ just true
update-P4 = refl

-- Updating one key does not disturb the others.
update-P4-preserves-0 : (ex₂-P4 ‼ 0) ≡ just true
update-P4-preserves-0 = refl

update-P4-preserves-2 : (ex₂-P4 ‼ 2) ≡ just true
update-P4-preserves-2 = refl

-- Inserting a new key extends the map.
ex₃-P4 : Assignment
ex₃-P4 = ex₁-P4 [ 5 ]≔ false

insert-P4-new : (ex₃-P4 ‼ 5) ≡ just false
insert-P4-new = refl

insert-P4-preserves-0 : (ex₃-P4 ‼ 0) ≡ just true
insert-P4-preserves-0 = refl

----- Tests for Problem 5 -----

-- Reuse the assignment from P4: x₀=true, x₁=false, x₂=true.
ρ-P5 : Assignment
ρ-P5 = ex₁-P4

-- Atom: a defined variable.
eval-atom : eval ρ-P5 (Var 0) ≡ just true
eval-atom = refl

-- Atom: an undefined variable.
eval-atom-missing : eval ρ-P5 (Var 99) ≡ nothing
eval-atom-missing = refl

-- Negation.
eval-neg-true  : eval ρ-P5 (¬ Var 0) ≡ just false
eval-neg-true  = refl

eval-neg-false : eval ρ-P5 (¬ Var 1) ≡ just true
eval-neg-false = refl

-- Negation propagates nothing.
eval-neg-undef : eval ρ-P5 (¬ Var 99) ≡ nothing
eval-neg-undef = refl

-- Conjunction truth table corners.
eval-and-tt : eval ρ-P5 (Var 0 ∧ Var 2) ≡ just true
eval-and-tt = refl

eval-and-tf : eval ρ-P5 (Var 0 ∧ Var 1) ≡ just false
eval-and-tf = refl

eval-and-ff : eval ρ-P5 (Var 1 ∧ Var 1) ≡ just false
eval-and-ff = refl

-- Disjunction truth table corners.
eval-or-tt : eval ρ-P5 (Var 0 ∨ Var 2) ≡ just true
eval-or-tt = refl

eval-or-tf : eval ρ-P5 (Var 0 ∨ Var 1) ≡ just true
eval-or-tf = refl

eval-or-ff : eval ρ-P5 (Var 1 ∨ Var 1) ≡ just false
eval-or-ff = refl

-- Strict propagation: an undefined variable poisons the whole formula,
-- even when the other side would have determined the result.
eval-strict-and : eval ρ-P5 (Var 1 ∧ Var 99) ≡ nothing
eval-strict-and = refl

eval-strict-or : eval ρ-P5 (Var 0 ∨ Var 99) ≡ nothing
eval-strict-or = refl

-- A mixed formula: (x₀ ∧ ¬ x₁) ∨ x₂  with our assignment = (T ∧ ¬F) ∨ T = true.
eval-mixed : eval ρ-P5 ((Var 0 ∧ ¬ Var 1) ∨ Var 2) ≡ just true
eval-mixed = refl

----- Tests for Problem 6 -----

-- Reuse the assignment: x₀=true, x₁=false, x₂=true.
ρ-P6 : Assignment
ρ-P6 = ex₁-P4

-- Positive literal of a defined variable.
eval-nnf-pos : eval-nnf ρ-P6 (lit (pos 0)) ≡ just true
eval-nnf-pos = refl

-- Negative literal flips the value.
eval-nnf-neg : eval-nnf ρ-P6 (lit (neg 1)) ≡ just true
eval-nnf-neg = refl

-- Negative literal on an undefined variable still propagates nothing.
eval-nnf-neg-undef : eval-nnf ρ-P6 (lit (neg 99)) ≡ nothing
eval-nnf-neg-undef = refl

-- Conjunction.
eval-nnf-and : eval-nnf ρ-P6 (lit (pos 0) ∧ₙ lit (neg 1)) ≡ just true
eval-nnf-and = refl

-- Disjunction with one undefined side: strict, so nothing.
eval-nnf-or-undef : eval-nnf ρ-P6 (lit (pos 0) ∨ₙ lit (pos 99)) ≡ nothing
eval-nnf-or-undef = refl

-- Soundness of to-nnf on examples: eval ρ φ ≡ eval-nnf ρ (to-nnf φ).

-- Plain atom.
to-nnf-sound-atom : eval ρ-P6 (Var 0) ≡ eval-nnf ρ-P6 (to-nnf (Var 0))
to-nnf-sound-atom = refl

-- Double negation: eval reduces ¬¬x₀ to true; to-nnf collapses it to pos 0.
to-nnf-sound-dbl : eval ρ-P6 (¬ ¬ Var 0) ≡ eval-nnf ρ-P6 (to-nnf (¬ ¬ Var 0))
to-nnf-sound-dbl = refl

-- De Morgan over ∧: ¬(x₀ ∧ x₁) with our ρ is ¬(T ∧ F) = T;
-- to-nnf gives ¬x₀ ∨ ¬x₁ which evaluates to F ∨ T = T.
to-nnf-sound-demorgan-∧ :
    eval ρ-P6 (¬ (Var 0 ∧ Var 1)) ≡ eval-nnf ρ-P6 (to-nnf (¬ (Var 0 ∧ Var 1)))
to-nnf-sound-demorgan-∧ = refl

-- De Morgan over ∨.
to-nnf-sound-demorgan-∨ :
    eval ρ-P6 (¬ (Var 0 ∨ Var 1)) ≡ eval-nnf ρ-P6 (to-nnf (¬ (Var 0 ∨ Var 1)))
to-nnf-sound-demorgan-∨ = refl

-- A mixed example combining everything.
to-nnf-sound-mixed :
    eval ρ-P6 (¬ ((¬ Var 0 ∨ Var 1) ∧ Var 2))
  ≡ eval-nnf ρ-P6 (to-nnf (¬ ((¬ Var 0 ∨ Var 1) ∧ Var 2)))
to-nnf-sound-mixed = refl

----- Tests for Problem 7 -----

-- A single literal as a CNF (one clause, one literal).
ex₁-P7 : CNF
ex₁-P7 = c-disj (d-lit (pos 0))

-- A single clause with three literals: x₀ ∨ ¬x₁ ∨ x₂.
ex₂-P7 : Disjunct
ex₂-P7 = pos 0 ∨ᵈ neg 1 ∨ᵈ d-lit (pos 2)

-- A CNF with two clauses: (x₀ ∨ ¬x₁) ∧ x₂.
ex₃-P7 : CNF
ex₃-P7 = (pos 0 ∨ᵈ d-lit (neg 1)) ∧ᶜ c-disj (d-lit (pos 2))

-- ∨ᵈ is right-associative: a ∨ᵈ b ∨ᵈ c parses as a ∨ᵈ (b ∨ᵈ c).
parse-∨ᵈ-right : pos 0 ∨ᵈ pos 1 ∨ᵈ d-lit (pos 2)
              ≡ pos 0 ∨ᵈ (pos 1 ∨ᵈ d-lit (pos 2))
parse-∨ᵈ-right = refl

-- ∧ᶜ is right-associative.
parse-∧ᶜ-right :
    d-lit (pos 0) ∧ᶜ d-lit (pos 1) ∧ᶜ c-disj (d-lit (pos 2))
  ≡ d-lit (pos 0) ∧ᶜ (d-lit (pos 1) ∧ᶜ c-disj (d-lit (pos 2)))
parse-∧ᶜ-right = refl

-- ∨ᵈ binds tighter than ∧ᶜ: a clause is a single unit at the conjunction level.
parse-∨ᵈ-tighter-than-∧ᶜ :
    pos 0 ∨ᵈ d-lit (pos 1) ∧ᶜ c-disj (d-lit (pos 2))
  ≡ (pos 0 ∨ᵈ d-lit (pos 1)) ∧ᶜ c-disj (d-lit (pos 2))
parse-∨ᵈ-tighter-than-∧ᶜ = refl

----- Tests for Problem 8 -----

-- Reuse the assignment: x₀=true, x₁=false, x₂=true.
ρ-P8 : Assignment
ρ-P8 = ex₁-P4

-- Single literal as a CNF.
eval-cnf-single : eval-cnf ρ-P8 (c-disj (d-lit (pos 0))) ≡ just true
eval-cnf-single = refl

-- Clause-level OR: ¬x₁ ∨ x₂ = T ∨ T = T even though x₂ isn't needed.
eval-cnf-clause-tt : eval-cnf ρ-P8 (c-disj (neg 1 ∨ᵈ d-lit (pos 2))) ≡ just true
eval-cnf-clause-tt = refl

-- All-false clause makes the CNF false.
eval-cnf-clause-ff : eval-cnf ρ-P8 (c-disj (neg 0 ∨ᵈ d-lit (pos 1))) ≡ just false
eval-cnf-clause-ff = refl

-- Top-level conjunction: (x₀ ∨ ¬x₁) ∧ x₂ = (T ∨ T) ∧ T = T.
ex₁-cnf : CNF
ex₁-cnf = (pos 0 ∨ᵈ d-lit (neg 1)) ∧ᶜ c-disj (d-lit (pos 2))

eval-cnf-two-clauses-sat : eval-cnf ρ-P8 ex₁-cnf ≡ just true
eval-cnf-two-clauses-sat = refl

-- One false clause kills the whole conjunction:
-- (¬x₀ ∨ x₁) ∧ x₂ = (F ∨ F) ∧ T = F.
ex₂-cnf : CNF
ex₂-cnf = (neg 0 ∨ᵈ d-lit (pos 1)) ∧ᶜ c-disj (d-lit (pos 2))

eval-cnf-falsified : eval-cnf ρ-P8 ex₂-cnf ≡ just false
eval-cnf-falsified = refl

-- Strict propagation: a single undefined literal poisons the result.
eval-cnf-strict : eval-cnf ρ-P8 (c-disj (d-lit (pos 99))) ≡ nothing
eval-cnf-strict = refl

-- Strict propagation through a clause: ¬x₁ ∨ x₉₉ — even though ¬x₁ would
-- satisfy the clause classically, strict semantics returns nothing.
eval-cnf-strict-clause : eval-cnf ρ-P8 (c-disj (neg 1 ∨ᵈ d-lit (pos 99))) ≡ nothing
eval-cnf-strict-clause = refl

-- Agreement with eval on Formula: the CNF (x₀ ∨ ¬x₁) ∧ x₂ and the
-- corresponding Formula evaluate to the same value.
eval-cnf-vs-eval :
    eval-cnf ρ-P8 ex₁-cnf ≡ eval ρ-P8 ((Var 0 ∨ ¬ Var 1) ∧ Var 2)
eval-cnf-vs-eval = refl

----- Tests for Problem 9 -----

-- Helper: solver-returned-and-evaluates-true. If the solver returns just ρ,
-- run eval-cnf ρ φ; expect Just true (the solver returned a model that
-- the evaluator accepts under strict semantics).
check-sat : CNF → Maybe (Maybe Bool)
check-sat φ = maybe-map (λ ρ → eval-cnf ρ φ) (solve-cnf φ)

-- ex₁-cnf from P8: (x₀ ∨ ¬x₁) ∧ x₂.
solve-ex₁-sat : check-sat ex₁-cnf ≡ just (just true)
solve-ex₁-sat = refl

-- ex₂-cnf from P8: (¬x₀ ∨ x₁) ∧ x₂.
solve-ex₂-sat : check-sat ex₂-cnf ≡ just (just true)
solve-ex₂-sat = refl

-- Single-literal CNF: trivially SAT.
ex-single : CNF
ex-single = c-disj (d-lit (pos 0))

solve-single : check-sat ex-single ≡ just (just true)
solve-single = refl

-- Unit propagation chain: x₀ ∧ (¬x₀ ∨ x₂).
-- Unit-prop x₀, simplifies to [x₂], unit-prop x₂. No branching.
ex-unit-prop : CNF
ex-unit-prop = d-lit (pos 0)
            ∧ᶜ c-disj (neg 0 ∨ᵈ d-lit (pos 2))

solve-unit-prop : check-sat ex-unit-prop ≡ just (just true)
solve-unit-prop = refl

-- Forces actual branching: (x₀ ∨ x₁) ∧ (¬x₀ ∨ x₁). No unit clause, both
-- polarities of x₀ appear, so DPLL must branch.
ex-branch : CNF
ex-branch = (pos 0 ∨ᵈ d-lit (pos 1)) ∧ᶜ c-disj (neg 0 ∨ᵈ d-lit (pos 1))

solve-branch : check-sat ex-branch ≡ just (just true)
solve-branch = refl

-- Trivial UNSAT: x₀ ∧ ¬x₀.
ex-unsat : CNF
ex-unsat = d-lit (pos 0) ∧ᶜ c-disj (d-lit (neg 0))

solve-unsat : solve-cnf ex-unsat ≡ nothing
solve-unsat = refl

-- Pigeonhole-like UNSAT on 2 vars: all four 2-literal clauses present.
-- Every assignment falsifies exactly one of them.
ex-pigeon-unsat : CNF
ex-pigeon-unsat = (pos 0 ∨ᵈ d-lit (pos 1)) ∧ᶜ
                  (pos 0 ∨ᵈ d-lit (neg 1)) ∧ᶜ
                  (neg 0 ∨ᵈ d-lit (pos 1)) ∧ᶜ
                  c-disj (neg 0 ∨ᵈ d-lit (neg 1))

solve-pigeon-unsat : solve-cnf ex-pigeon-unsat ≡ nothing
solve-pigeon-unsat = refl







