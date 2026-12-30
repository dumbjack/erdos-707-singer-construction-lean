# Erdős Problem 707: Singer Construction of Perfect Difference Sets

## 1. Overview

This repository provides a complete, self-contained Lean 4 formalization of **Singer's construction (1938)** of perfect difference sets, corresponding to `Erdos707.erdos_707.variants.singer_construction` in `google-deepmind/formal-conjectures`:

> For every prime power $q = r^k$, there exists a subset $B \subseteq \mathbb{N}$ of cardinality $q + 1$ that is a perfect difference set modulo $m = q^2 + q + 1$, meaning every nonzero element of $\mathbb{Z}/m\mathbb{Z}$ can be expressed uniquely as $a - b \pmod m$ with distinct $a, b \in B$.

## 2. Repository Structure

| File | Description |
| :--- | :--- |
| `Challenge.lean` | Statement-only module matching upstream (`sorry` retained intentionally for comparator verification). |
| `Solution.lean` | Complete, `sorry`-free Lean 4 proof of `Erdos707.erdos_707.variants.singer_construction`. |
| `comparator.json` | Palomar comparator configuration (`enable_nanoda: false`). |
| `formalization.yaml` | Structured metadata manifest (version `v0.4`). |
| `lakefile.toml` / `lake-manifest.json` / `lean-toolchain` | Build configuration pinned to Lean `v4.36.0` and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. |
| `.github/workflows/palomar-preflight.yml` | Official Palomar Preflight verification workflow. |
| `LICENSE` | Apache-2.0 license. |

## 3. Formalized Statements

| Theorem | Upstream File | Alignment Status |
| :--- | :--- | :--- |
| `Erdos707.erdos_707.variants.singer_construction` | `FormalConjectures/ErdosProblems/707.lean` (`afa871bc41c37d66121cea679f4e2c3553ac5e7a`) | `EXACT` |

```lean
def IsPerfectDifferenceSet (D : Set ℕ) (n : ℕ) : Prop :=
  D.offDiag.BijOn (fun (a, b) => (a - b : ZMod n)) {x : ZMod n | x ≠ 0}

theorem erdos_707.variants.singer_construction (p : ℕ) (hp : IsPrimePow p) :
    ∃ (B : Set ℕ), IsPerfectDifferenceSet B (p^2 + p + 1) ∧ B.ncard = p + 1
```

## 4. Proof Summary

Given a prime power $q = r^k$ ($r$ prime, $k \ge 1$), set $m = q^2 + q + 1$:

1. **Cubic field extension.** Using `GaloisField r k` ($F \cong \mathbb{F}_q$) and `GaloisField r (3 * k)` ($E \cong \mathbb{F}_{q^3}$), the polynomial $X^q - X$ divides $X^{q^3} - X$ and hence splits in $E$, giving a field embedding $F \hookrightarrow E$ of degree $[E : F] = 3$.
2. **Cyclic group decomposition.** Let $g$ generate the cyclic group $E^\times$ of order $q^3 - 1 = m(q - 1)$. The image of $F^\times$ in $E^\times$ equals $\{u \in E^\times : u^{q-1} = 1\}$, so every $u \in E^\times$ decomposes uniquely as $u = g^i c$ with $0 \le i < m$ and $c \in F^\times$. In particular, for $0 < d < m$, $g^d \notin F$.
3. **Hyperplane definition and cardinality.** Choose a nonzero $F$-linear functional $\psi : E \to_F F$ (a basis coordinate), and set $B = \{i \in \{0, \dots, m - 1\} : \psi(g^i) = 0\}$. Since $\dim_F(\ker \psi) = 2$, counting nonzero elements of $\ker \psi$ by $F^\times$-cosets yields $|B| (q - 1) = q^2 - 1$, hence $|B| = q + 1$.
4. **Unique differences.** For $0 < d < m$, let $H = \ker \psi$ and $H' = \ker(x \mapsto \psi(g^d x))$. Since $[E : F] = 3$ is prime and $g^d \notin F$, the elements $1, g^d, g^{2d}$ are linearly independent over $F$, so the 2-dimensional subspace $H$ cannot be invariant under multiplication by $g^d$. Thus $H \neq H'$, $H \sqcup H' = \top$, and $\dim_F(H \cap H') = 1$. Its $q - 1$ nonzero elements form a single $F^\times$-coset, giving a unique $j \in \{0, \dots, m - 1\}$ with $j \in B$ and $(j + d) \bmod m \in B$.

## 5. Toolchain and Dependencies

- **Lean toolchain:** `leanprover/lean4:v4.36.0`
- **Mathlib commit:** `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **External dependencies:** Mathlib only (no `FormalConjecturesUtil` or custom axioms).

## 6. Verification and Reproduction

```bash
lake build Challenge Solution
lake env lean --stdin <<< 'import Solution
#print axioms Erdos707.erdos_707.variants.singer_construction'
```

Expected axiom output:

```text
'Erdos707.erdos_707.variants.singer_construction' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## 7. Upstream Alignment Notes

- `IsPerfectDifferenceSet` matches `FormalConjecturesForMathlib/Data/ZMod/PerfectDifferenceSet.lean` verbatim.
- `Erdos707.erdos_707.variants.singer_construction` matches `FormalConjectures/ErdosProblems/707.lean` at commit `afa871bc41c37d66121cea679f4e2c3553ac5e7a` verbatim.
- No `sorry`, `admit`, `native_decide`, or custom axioms occur in `Solution.lean`.

## 8. Primary Mathematical References

- James Singer, *A theorem in finite projective geometry and some applications to number theory*, Trans. Amer. Math. Soc. 43 (1938), no. 3, 377–385. [doi:10.1090/S0002-9947-1938-1501951-4](https://doi.org/10.1090/S0002-9947-1938-1501951-4)
- Erdős Problem 707: [erdosproblems.com/707](https://www.erdosproblems.com/707)
- `google-deepmind/formal-conjectures`: [`FormalConjectures/ErdosProblems/707.lean`](https://github.com/google-deepmind/formal-conjectures/blob/afa871bc41c37d66121cea679f4e2c3553ac5e7a/FormalConjectures/ErdosProblems/707.lean)

## 9. Related Formalizations and Prior Art

- No existing formalization of `Erdos707.erdos_707.variants.singer_construction` was found in `google-deepmind/formal-conjectures` (`upstream/main`, open/merged PRs), the Palomar Registry, or `dumbjack` repositories as of 2026-12-30.

## 10. Maintainer and AI Assistance Disclosure

**Author / Maintainer:** 洪浩淼 (Hong Haomiao) — GitHub: [`dumbjack`](https://github.com/dumbjack) — `281856524+dumbjack@users.noreply.github.com`

Hong Haomiao directed the project, established the research selection criteria, coordinated the AI-assisted workflow, and maintains the repository. Gemini Neon generated and refined the Lean formalization and assisted with verification under human direction.

## 11. License

Licensed under the Apache License, Version 2.0. See [`LICENSE`](LICENSE).
