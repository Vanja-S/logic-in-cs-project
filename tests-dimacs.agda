module tests-dimacs where

-- Tests the DIMACS solver on the instances in SAT-problems/. There is no GHC
-- backend available to read files at runtime, so each problem is embedded here
-- as a string literal that mirrors the corresponding .cnf file, and checked by
-- refl. The .cnf files are the canonical artifacts; keep these in sync.

open import dimacs using (solveDIMACS; solveDIMACS-SAT; isSat)
open import Data.String using (String)
open import Data.Bool using (Bool; true; false)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

------------------------------------------------------------------------
-- SAT-problems/sat-a.cnf
------------------------------------------------------------------------

sat-a : String
sat-a = "c satisfiable: model x1=T x2=T x3=F
p cnf 3 3
1 -2 0
2 3 0
-1 -3 0"

test-sat-a          : isSat (solveDIMACS sat-a)     ≡ true
test-sat-a          = refl
test-sat-a-verified : isSat (solveDIMACS-SAT sat-a) ≡ true
test-sat-a-verified = refl

------------------------------------------------------------------------
-- SAT-problems/sat-chain.cnf
------------------------------------------------------------------------

sat-chain : String
sat-chain = "c satisfiable, solved purely by unit propagation
c x1, then x1->x2, x2->x3, x3->x4
p cnf 4 4
1 0
-1 2 0
-2 3 0
-3 4 0"

test-sat-chain : isSat (solveDIMACS sat-chain) ≡ true
test-sat-chain = refl

------------------------------------------------------------------------
-- SAT-problems/sat-branch.cnf
------------------------------------------------------------------------

sat-branch : String
sat-branch = "c satisfiable, requires branching (no unit clauses initially)
p cnf 3 4
1 2 0
-1 3 0
-2 3 0
1 -3 0"

test-sat-branch          : isSat (solveDIMACS sat-branch)     ≡ true
test-sat-branch          = refl
test-sat-branch-verified : isSat (solveDIMACS-SAT sat-branch) ≡ true
test-sat-branch-verified = refl

------------------------------------------------------------------------
-- SAT-problems/unsat-unit.cnf
------------------------------------------------------------------------

unsat-unit : String
unsat-unit = "c unsatisfiable: x1 forced true and false
p cnf 2 3
1 0
-1 2 0
-1 -2 0"

test-unsat-unit : isSat (solveDIMACS unsat-unit) ≡ false
test-unsat-unit = refl

------------------------------------------------------------------------
-- SAT-problems/unsat-2var.cnf
------------------------------------------------------------------------

unsat-2var : String
unsat-2var = "c unsatisfiable: all four clauses over 2 variables
p cnf 2 4
1 2 0
1 -2 0
-1 2 0
-1 -2 0"

test-unsat-2var : isSat (solveDIMACS unsat-2var) ≡ false
test-unsat-2var = refl
