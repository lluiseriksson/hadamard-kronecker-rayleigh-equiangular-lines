# Hadamard–Walsh Schur Borders, Galois–Rayleigh Moment Sandwich & Non-Cyclic Kronecker–Weber Equiangular Lines

[![Verify Pure-Z/Q Python & Lean 4.36.0](https://github.com/lluiseriksson/hadamard-kronecker-rayleigh-equiangular-lines/actions/workflows/ci.yml/badge.svg)](https://github.com/lluiseriksson/hadamard-kronecker-rayleigh-equiangular-lines/actions/workflows/ci.yml)

Companion exact verification repository (`426` zero-float AST-audited assertions, `5/5` adversarial `pytest`, `24` standalone Mathlib-free Lean 4.36.0 theorems) for:

> **The Galois–Rayleigh Moment Sandwich, Hadamard–Walsh Multi-Rank Schur Borders, Non-Cyclic Kronecker–Weber Abelian Hierarchies, and Exact Multi-Quadratic / Composite-Cyclotomic $LDL^T$ Realizations for Real Equiangular Lines**
> Lluis Eriksson (2026)

## Reproduce Everything

```bash
python scripts/verify_hadamard_rayleigh.py
pytest -v
cd lean && lake build && lake env lean AuditAxioms.lean
```

## License

MIT License (see `LICENSE`).
