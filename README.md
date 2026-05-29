# Logic in Agda

Course project for Logic in Computer Science, UL Faculty of Mathematics and Physics.
Co-authored by @Vanja-S and @TomJonatanLeo.

## Files

- `project.agda` — Problems 1–12: `Formula`, `NNF`, `toNNF`, `Assignment`,
  evaluators, `CNF`, DPLL (`solveCNF`), proof-carrying `solveSAT`, Tseytin
  (`toCNF`), and `solveFormula`.
- `test.agda` — unit tests for Problems 1–12.
- `dimacs.agda` — DIMACS CNF parser (`solveDIMACS`) and its tests.
- `tests-dimacs.agda` — tests over the files in `SAT-problems/`.
- `SAT-problems/` — DIMACS `.cnf` instances.

## Running

Tests are `refl` equations: typechecking the file runs them.

```
agda test.agda
agda dimacs.agda
agda tests-dimacs.agda
```

Exit 0 = all tests pass.

## Adding a CNF problem

No GHC backend here, so Agda can't read files at runtime. A test mirrors the
`.cnf` text as a string literal.

1. Add `SAT-problems/my.cnf` in DIMACS format. Variable `k` is `Pos k`/`Neg k`;
   `0` ends a clause, so variables start at 1.
2. Mirror it in `tests-dimacs.agda` and assert the verdict:

   ```agda
   my : String
   my = "p cnf 2 1
   1 -2 0"

   test-my : isSat (solveDIMACS my) ≡ true
   test-my = refl
   ```
3. `agda tests-dimacs.agda`. If the verdict is wrong, the error reports the
   real Bool (e.g. `false != true`); flip the test.

For a SAT instance, `solveDIMACS-SAT` returns the model with a proof it
satisfies the formula.
