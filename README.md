# 3D Nonlinear Magnetic / Convection–Reaction Schrödinger Calderón: Full, Local Partial-Data (`Γ × Γ`), and Disjoint Opposite-Face (`F_+ × F_-`) Uniqueness & Stability (Lean 4.36.0)

Standalone, axiom-clean Lean 4.36.0 + Mathlib formalization of **all 3 rungs of Track G** for the 3D nonlinear magnetic / convection–reaction Schrödinger equation
```text
-Δ u + ∑_{k=1}^N (u^k ⟨A_k(x), ∇u⟩ + q_{k+1}(x) u^{k+1}) = 0   in Q_L = (-L/2, L/2)³,   u|_{∂Q_L} = g,
```
in realizable weak `H¹(Q_L)` energy space with **zero gauge ambiguity** (all 3 Cartesian components of `A_k` AND `q_{k+1}` are recovered simultaneously) and **zero `div A_k = 0` or boundary-vanishing restrictions**:

1. **`nonlinear_convection_schrodinger_uniqueness_3d`** & **`nonlinear_convection_schrodinger_log_stability_3d`** (Rung 1): Global simultaneous uniqueness and sharp single-logarithmic `O((log(1/δ))⁻¹)` `H⁻¹(Q_L)` stability for continuous bounded coefficients (zero `C¹`, zero CGOs).
2. **`partialData_nonlinear_convection_schrodinger_uniqueness_3d`** & **`partialData_nonlinear_convection_schrodinger_interior_log_stability_3d`** (Rung 2): Local partial-data (`Γ × Γ`, missing the entire face `{x₀ = -L/2}`) full-box simultaneous uniqueness and sharp single-logarithmic `O((log(1/δ))⁻¹)` interior `H⁻¹(Q_L)` stability on every slab `{x₀ ≥ -L/2 + η}` for continuous bounded coefficients (zero CGOs, zero Runge).
3. **`disjointFace_nonlinear_convection_schrodinger_uniqueness_3d`** & **`disjointFace_nonlinear_convection_schrodinger_stability_3d`** (Rung 3): **Disjoint opposite-face (`F_+ × F_-`, `supp g ∩ supp h = ∅`)** full-box simultaneous uniqueness, **double-log `O((log log(1/δ))^{-1/5})`** `H⁻¹(Q_L)` stability for all 3 components of `u₀^{k-1}(A_k - B_k)`, and **triple-log `O((log log log(1/δ))^{-1/5})`** `H⁻¹(Q_L)` stability for `Qtilde` and `u₀^k (q_{k+1} - p_{k+1})` for `C¹` coefficients.
4. **`concrete_disjointFace_nonlinear_convection_schrodinger_witness_3d`**: Non-vacuous concrete 3D witness on `Q_1` (`N = 1`, `A₁(x) = ((1+x₀)/2, 1/2, 1/2)` with `div A₁ ≡ 1/2 ≠ 0` everywhere, `q₂ ≡ 1` vs `0`) exhibiting realizable small weak `H¹` solutions with strictly separated disjoint opposite-face DtN pairings.

## Verification

```bash
python3 check.py
lake build Palomar.Challenge
```
