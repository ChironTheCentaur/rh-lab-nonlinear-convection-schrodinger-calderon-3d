/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace BigOperators

namespace NonlinearConvectionSchrodingerCalderon3DChallenge

abbrev Rd (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev R3 := EuclideanSpace ℝ (Fin 3)
abbrev b3 : OrthonormalBasis (Fin 3) ℝ R3 := EuclideanSpace.basisFun (Fin 3) ℝ
abbrev AnisoMatR (d : ℕ) := Rd d → Matrix (Fin d) (Fin d) ℝ

def boxCoordEquiv {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d)) : (Fin d → ℝ) ≃ᵐ Rd d :=
  (MeasurableEquiv.toLp 2 (Fin d → ℝ)).trans b.repr.symm.toHomeomorph.toMeasurableEquiv
def boxCube (d : ℕ) (L : ℝ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun _ : Fin d => Set.Ioc (-L / 2) (L / 2)
def boxPoint {m : ℕ} (b : OrthonormalBasis (Fin (m + 1)) ℝ (Rd (m + 1))) (j : Fin (m + 1))
    (t : ℝ) (y : Fin m → ℝ) : Rd (m + 1) :=
  boxCoordEquiv b (j.insertNth t y)
def boxSetND {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d)) (L : ℝ) : Set (Rd d) :=
  {x : Rd d | ∀ j : Fin d, ⟪b j, x⟫ ∈ Set.Ioc (-L / 2) (L / 2)}
noncomputable def gradVec {d : ℕ} (u : Rd d → ℝ) (x : Rd d) : Fin d → ℝ :=
  fun i => fderiv ℝ u x (EuclideanSpace.single i 1)
def VanishesBoxBdryR (L : ℝ) (e : R3 → ℝ) : Prop :=
  ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
    e (boxPoint b3 j (L / 2) y) = 0 ∧ e (boxPoint b3 j (-L / 2) y) = 0

noncomputable abbrev μBox3 (L : ℝ) : Measure R3 := volume.restrict (boxSetND b3 L)
noncomputable abbrev H1Ambient (L : ℝ) := Lp (EuclideanSpace ℝ (Fin 4)) 2 (μBox3 L)

noncomputable def jet4 (u : R3 → ℝ) (x : R3) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 (fun k : Fin 4 => Fin.cases (u x) (fun j : Fin 3 => gradVec u x j) k)
def IsH1Jet (L : ℝ) (u : R3 → ℝ) (U : H1Ambient L) : Prop :=
  (U : R3 → EuclideanSpace ℝ (Fin 4)) =ᵐ[μBox3 L] jet4 u

def H1Box3 (L : ℝ) : Set (H1Ambient L) :=
  { U : H1Ambient L |
    ∀ (φ : R3 → ℝ), ContDiff ℝ 2 φ → VanishesBoxBdryR L φ → ∀ j : Fin 3,
      ∫ x, ((U x : EuclideanSpace ℝ (Fin 4)) 0 * gradVec φ x j +
            (U x : EuclideanSpace ℝ (Fin 4)) j.succ * φ x) ∂(μBox3 L) = 0 }

def H10Box3 (L : ℝ) : Set (H1Ambient L) :=
  closure { U : H1Ambient L |
    ∃ (e : R3 → ℝ), ContDiff ℝ 2 e ∧ VanishesBoxBdryR L e ∧ IsH1Jet L e U }

noncomputable def h1AnisoBilin (L : ℝ) (A : AnisoMatR 3) (U V : H1Ambient L) : ℝ :=
  ∫ x, dotProduct (fun i : Fin 3 => (U x : EuclideanSpace ℝ (Fin 4)) i.succ)
    ((A x).mulVec (fun j : Fin 3 => (V x : EuclideanSpace ℝ (Fin 4)) j.succ)) ∂(μBox3 L)

def IsWeakH1AnisoHarmonic (L : ℝ) (A : AnisoMatR 3) (U : H1Ambient L) : Prop :=
  U ∈ H1Box3 L ∧ ∀ E ∈ H10Box3 L, h1AnisoBilin L A U E = 0

def closedBox3 (L : ℝ) : Set R3 :=
  boxCoordEquiv b3 '' (Set.univ.pi fun _ : Fin 3 => Set.Icc (-L / 2) (L / 2))

noncomputable def dirDerivR {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d)) (j : Fin d)
    (f : Rd d → ℝ) (x : Rd d) : ℝ :=
  fderiv ℝ f x (b j)

noncomputable def gradR3 (u : R3 → ℝ) (x : R3) : R3 :=
  WithLp.toLp 2 (gradVec u x)

noncomputable def h1BoxNormSmooth (L : ℝ) (g : R3 → ℝ) : ℝ :=
  Real.sqrt ((∫ x in boxSetND b3 L, (g x) ^ 2) +
    (∫ x in boxSetND b3 L, ∑ i : Fin 3, (gradVec g x i) ^ 2))

noncomputable def convNonlinVec (N : ℕ) (A : ℕ → R3 → R3) (v : R3 → ℝ) (x : R3) : R3 :=
  ∑ k ∈ Finset.Icc 1 N, (v x) ^ k • A k x

def convNonlinReact (N : ℕ) (q : ℕ → R3 → ℝ) (v : R3 → ℝ) (x : R3) : ℝ :=
  ∑ k ∈ Finset.Icc 1 N, q (k + 1) x * (v x) ^ (k + 1)

noncomputable def convSchrodBilin (L : ℝ) (N : ℕ) (A : ℕ → R3 → R3) (q : ℕ → R3 → ℝ)
    (u : R3 → ℝ) (U H : H1Ambient L) : ℝ :=
  ∫ x, (dotProduct (fun i : Fin 3 => (U x : EuclideanSpace ℝ (Fin 4)) i.succ)
          (fun j : Fin 3 => (H x : EuclideanSpace ℝ (Fin 4)) j.succ) +
        (dotProduct (fun i : Fin 3 => convNonlinVec N A u x i)
            (fun j : Fin 3 => (U x : EuclideanSpace ℝ (Fin 4)) j.succ) +
          convNonlinReact N q u x) * (H x : EuclideanSpace ℝ (Fin 4)) 0) ∂(μBox3 L)

def IsWeakH1ConvSchrodSol (L : ℝ) (N : ℕ) (A : ℕ → R3 → R3) (q : ℕ → R3 → ℝ)
    (g u : R3 → ℝ) (U : H1Ambient L) : Prop :=
  Continuous u ∧ U ∈ H1Box3 L ∧
  (fun x => (U x : EuclideanSpace ℝ (Fin 4)) 0) =ᵐ[μBox3 L] u ∧
  (∀ G : H1Ambient L, IsH1Jet L g G → U - G ∈ H10Box3 L) ∧
  (∀ E ∈ H10Box3 L, convSchrodBilin L N A q u U E = 0)

def HasWeakH1ConvDtNClose (L : ℝ) (N : ℕ) (A B : ℕ → R3 → R3) (q p : ℕ → R3 → ℝ) (r : ℝ)
    (P_D P_N : (R3 → ℝ) → Prop) (δ : ℝ) : Prop :=
  ∀ (g h : R3 → ℝ), ContDiff ℝ 2 g → ContDiff ℝ 2 h → P_D g → P_N h →
    ∀ (u₁ u₂ : R3 → ℝ) (U₁ U₂ H : H1Ambient L),
      IsH1Jet L h H →
      IsWeakH1ConvSchrodSol L N A q g u₁ U₁ → (∀ x ∈ closedBox3 L, |u₁ x| ≤ r) →
      IsWeakH1ConvSchrodSol L N B p g u₂ U₂ → (∀ x ∈ closedBox3 L, |u₂ x| ≤ r) →
      |convSchrodBilin L N A q u₁ U₁ H - convSchrodBilin L N B p u₂ U₂ H| ≤ δ * h1BoxNormSmooth L h

def VanishesInaccFace (L : ℝ) (g : R3 → ℝ) : Prop :=
  ∀ x : R3, x 0 = -L / 2 → g x = 0

def VanishesOffTopFace (L : ℝ) (g : R3 → ℝ) : Prop :=
  ∀ x : R3, (x 0 = -L / 2 ∨ x 1 = -L / 2 ∨ x 1 = L / 2 ∨ x 2 = -L / 2 ∨ x 2 = L / 2) → g x = 0

def VanishesOffBotFace (L : ℝ) (h : R3 → ℝ) : Prop :=
  ∀ x : R3, (x 0 = L / 2 ∨ x 1 = -L / 2 ∨ x 1 = L / 2 ∨ x 2 = -L / 2 ∨ x 2 = L / 2) → h x = 0

noncomputable def dirSine1D (L : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  Real.sqrt (2 / L) * Real.sin (Real.pi * ((k : ℝ) + 1) * (t + L / 2) / L)

noncomputable def faceHarmFreq (L : ℝ) (n₁ n₂ : ℕ) : ℝ :=
  (Real.pi / L) * Real.sqrt (((n₁ : ℝ) + 1) ^ 2 + ((n₂ : ℝ) + 1) ^ 2)

noncomputable def topFaceHarm (L : ℝ) (n₁ n₂ : ℕ) (x : R3) : ℝ :=
  Real.sinh (faceHarmFreq L n₁ n₂ * (x 0 + L / 2)) *
    dirSine1D L n₁ (x 1) * dirSine1D L n₂ (x 2)

/-- **Theorem 1 (Global Simultaneous Inductive Uniqueness — Track G Rung 1):**
Small-data weak `H¹` DtN equality (`δ = 0`) for `-Δ u + ∑_{k=1}^N (u^k ⟨A_k, ∇u⟩ + q_{k+1} u^{k+1}) = 0`
simultaneously determines ALL 3 components `A_k = B_k` (zero gauge ambiguity, zero `C¹` / `div A_k = 0` /
boundary-vanishing assumption!) AND `q_{k+1} = p_{k+1}` on `closedBox3 L` for all `1 ≤ k ≤ N`. -/
theorem nonlinear_convection_schrodinger_uniqueness_3d {L M_A M_q : ℝ} (hL : 0 < L)
    (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q) (N : ℕ) :
    ∃ r : ℝ, 0 < r ∧ ∀ (A B : ℕ → R3 → R3) (q p : ℕ → R3 → ℝ),
      (∀ j ∈ Finset.Icc 1 N, Continuous (A j)) → (∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖A j x‖ ≤ M_A) →
      (∀ j ∈ Finset.Icc 1 N, Continuous (B j)) → (∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖B j x‖ ≤ M_A) →
      (∀ j ∈ Finset.Icc 1 N, Continuous (q (j + 1))) → (∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q (j + 1) x| ≤ M_q) →
      (∀ j ∈ Finset.Icc 1 N, Continuous (p (j + 1))) → (∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |p (j + 1) x| ≤ M_q) →
      HasWeakH1ConvDtNClose L N A B q p r (fun _ => True) (fun _ => True) 0 →
      ∀ k ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, A k x = B k x ∧ q (k + 1) x = p (k + 1) x := by
  sorry

/-- **Theorem 2 (Global Sharp `O((log(1/δ))⁻¹)` `H⁻¹(Q_L)` Stability — Track G Rung 1):**
For all `0 < δ ≤ 1/3`, if lower orders `< k` agree and small-data weak `H¹` DtN maps are `δ`-close,
all 3 components `(A_k - B_k)_j` and `q_{k+1} - p_{k+1}` satisfy uniform `O((log(1/δ))⁻¹)` stability. -/
theorem nonlinear_convection_schrodinger_log_stability_3d {L M_A M_q : ℝ} (hL : 0 < L)
    (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q) (N : ℕ) {k : ℕ} (hk : k ∈ Finset.Icc 1 N) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ (δ : ℝ), 0 < δ → δ ≤ 1 / 3 →
      ∀ (A B : ℕ → R3 → R3) (q p : ℕ → R3 → ℝ),
        (∀ j ∈ Finset.Icc 1 N, Continuous (A j)) → (∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖A j x‖ ≤ M_A) →
        (∀ j ∈ Finset.Icc 1 N, Continuous (B j)) → (∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖B j x‖ ≤ M_A) →
        (∀ j ∈ Finset.Icc 1 N, Continuous (q (j + 1))) → (∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q (j + 1) x| ≤ M_q) →
        (∀ j ∈ Finset.Icc 1 N, Continuous (p (j + 1))) → (∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |p (j + 1) x| ≤ M_q) →
        (∀ j, 1 ≤ j → j < k → ∀ x ∈ closedBox3 L, A j x = B j x ∧ q (j + 1) x = p (j + 1) x) →
        HasWeakH1ConvDtNClose L N A B q p r (fun _ => True) (fun _ => True) δ →
        ∀ φ : R3 → ℝ, ContDiff ℝ 1 φ → VanishesBoxBdryR L φ →
          (∀ j : Fin 3, |∫ x in boxSetND b3 L, (A k x j - B k x j) * φ x| ≤
            C * (Real.log (1 / δ))⁻¹ * h1BoxNormSmooth L φ) ∧
          |∫ x in boxSetND b3 L, (q (k + 1) x - p (k + 1) x) * φ x| ≤
            C * (Real.log (1 / δ))⁻¹ * h1BoxNormSmooth L φ := by
  sorry

/-- **Theorem 3 (Local Partial-Data `Γ × Γ` Simultaneous Uniqueness — Track G Rung 2):**
Local partial-data weak `H¹` DtN equality (`g, h` vanishing on the inaccessible face `{x₀ = -L/2}`)
simultaneously determines ALL `A_k = B_k` (all 3 components) and `q_{k+1} = p_{k+1}` on `closedBox3 L`. -/
theorem partialData_nonlinear_convection_schrodinger_uniqueness_3d {L M_A M_q : ℝ} (hL : 0 < L)
    (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q) (N : ℕ) :
    ∃ r : ℝ, 0 < r ∧ ∀ (A B : ℕ → R3 → R3) (q p : ℕ → R3 → ℝ),
      (∀ j ∈ Finset.Icc 1 N, Continuous (A j)) → (∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖A j x‖ ≤ M_A) →
      (∀ j ∈ Finset.Icc 1 N, Continuous (B j)) → (∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖B j x‖ ≤ M_A) →
      (∀ j ∈ Finset.Icc 1 N, Continuous (q (j + 1))) → (∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q (j + 1) x| ≤ M_q) →
      (∀ j ∈ Finset.Icc 1 N, Continuous (p (j + 1))) → (∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |p (j + 1) x| ≤ M_q) →
      HasWeakH1ConvDtNClose L N A B q p r (VanishesInaccFace L) (VanishesInaccFace L) 0 →
      ∀ k ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, A k x = B k x ∧ q (k + 1) x = p (k + 1) x := by
  sorry

/-- **Theorem 4 (Local Partial-Data `Γ × Γ` Sharp `O((log(1/δ))⁻¹)` Interior `H⁻¹` Stability — Track G Rung 2):**
On every interior slab `{x₀ ≥ -L/2 + η}` (`0 < η ≤ L`), local partial-data (`Γ × Γ`) `δ`-closeness
(`0 < δ ≤ 1/3`) implies sharp single-logarithmic `O((log(1/δ))⁻¹)` stability for all 3 components
`(A_k - B_k)_j` and `q_{k+1} - p_{k+1}` (continuous coefficients only, ZERO `C¹` / CGO / Runge). -/
theorem partialData_nonlinear_convection_schrodinger_interior_log_stability_3d
    {L η M_A M_q : ℝ} (hL : 0 < L) (hη : 0 < η) (hηL : η ≤ L)
    (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q) (N : ℕ) {k : ℕ} (hk : k ∈ Finset.Icc 1 N) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ (δ : ℝ), 0 < δ → δ ≤ 1 / 3 →
      ∀ (A B : ℕ → R3 → R3) (q p : ℕ → R3 → ℝ),
        (∀ j ∈ Finset.Icc 1 N, Continuous (A j)) → (∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖A j x‖ ≤ M_A) →
        (∀ j ∈ Finset.Icc 1 N, Continuous (B j)) → (∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖B j x‖ ≤ M_A) →
        (∀ j ∈ Finset.Icc 1 N, Continuous (q (j + 1))) → (∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q (j + 1) x| ≤ M_q) →
        (∀ j ∈ Finset.Icc 1 N, Continuous (p (j + 1))) → (∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |p (j + 1) x| ≤ M_q) →
        (∀ j, 1 ≤ j → j < k → ∀ x ∈ closedBox3 L, A j x = B j x ∧ q (j + 1) x = p (j + 1) x) →
        HasWeakH1ConvDtNClose L N A B q p r (VanishesInaccFace L) (VanishesInaccFace L) δ →
        ∀ φ : R3 → ℝ, ContDiff ℝ 1 φ → VanishesBoxBdryR L φ →
          (∀ x : R3, x 0 ≤ -L / 2 + η → φ x = 0) →
          (∀ j : Fin 3, |∫ x in boxSetND b3 L, (A k x j - B k x j) * φ x| ≤
            C * (Real.log (1 / δ))⁻¹ * h1BoxNormSmooth L φ) ∧
          |∫ x in boxSetND b3 L, (q (k + 1) x - p (k + 1) x) * φ x| ≤
            C * (Real.log (1 / δ))⁻¹ * h1BoxNormSmooth L φ := by
  sorry

/-- **Theorem 5 (Disjoint Opposite-Face `F_+ × F_-` Full-Box Simultaneous Uniqueness — Track G Rung 3):**
Disjoint opposite-face (`supp g ⊆ F_+`, `supp h ⊆ F_-`, `supp g ∩ supp h = ∅`) weak `H¹` DtN equality
simultaneously recovers ALL `C¹` convection fields `A_k = B_k` (all 3 components, zero gauge ambiguity)
and reaction potentials `q_{k+1} = p_{k+1}` identically on `closedBox3 L`. -/
theorem disjointFace_nonlinear_convection_schrodinger_uniqueness_3d
    {L M_A M_dA M_q M_dq : ℝ} (hL : 0 < L)
    (hMA : 0 ≤ M_A) (hMdA : 0 ≤ M_dA) (hMq : 0 ≤ M_q) (hMdq : 0 ≤ M_dq) (N : ℕ) :
    ∃ r : ℝ, 0 < r ∧ ∀ (A B : ℕ → R3 → R3) (q p : ℕ → R3 → ℝ),
      (∀ j ∈ Finset.Icc 1 N, ContDiff ℝ 1 (A j)) → (∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖A j x‖ ≤ M_A) →
      (∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖fderiv ℝ (A j) x‖ ≤ M_dA) →
      (∀ j ∈ Finset.Icc 1 N, ContDiff ℝ 1 (B j)) → (∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖B j x‖ ≤ M_A) →
      (∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖fderiv ℝ (B j) x‖ ≤ M_dA) →
      (∀ j ∈ Finset.Icc 1 N, ContDiff ℝ 1 (q (j + 1))) → (∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q (j + 1) x| ≤ M_q) →
      (∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖fderiv ℝ (q (j + 1)) x‖ ≤ M_dq) →
      (∀ j ∈ Finset.Icc 1 N, ContDiff ℝ 1 (p (j + 1))) → (∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |p (j + 1) x| ≤ M_q) →
      (∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖fderiv ℝ (p (j + 1)) x‖ ≤ M_dq) →
      HasWeakH1ConvDtNClose L N A B q p r (VanishesOffTopFace L) (VanishesOffBotFace L) 0 →
      ∀ k ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, A k x = B k x ∧ q (k + 1) x = p (k + 1) x := by
  sorry

/-- **Theorem 6 (Disjoint Opposite-Face `F_+ × F_-` Double-Log Convection & Triple-Log Reaction Stability — Track G Rung 3):**
For all `0 < δ ≤ exp(-27)`, disjoint opposite-face (`F_+ × F_-`) `δ`-closeness yields uniform
double-log `O((log log(1/δ))^{-1/5})` `H⁻¹` stability for all 3 components of `u₀^{k-1}(A_k - B_k)`
AND triple-log `O((log log log(1/δ))^{-1/5})` `H⁻¹` stability for both `Qtilde` and `u₀^k (q_{k+1} - p_{k+1})`. -/
theorem disjointFace_nonlinear_convection_schrodinger_stability_3d
    {L M_A M_dA M_q M_dq : ℝ} (hL : 0 < L)
    (hMA : 0 ≤ M_A) (hMdA : 0 ≤ M_dA) (hMq : 0 ≤ M_q) (hMdq : 0 ≤ M_dq)
    (N : ℕ) {k : ℕ} (hk : k ∈ Finset.Icc 1 N) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ (δ : ℝ), 0 < δ → δ ≤ Real.exp (-27) →
      ∀ (A B : ℕ → R3 → R3) (q p : ℕ → R3 → ℝ),
        (∀ j ∈ Finset.Icc 1 N, ContDiff ℝ 1 (A j)) → (∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖A j x‖ ≤ M_A) →
        (∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖fderiv ℝ (A j) x‖ ≤ M_dA) →
        (∀ j ∈ Finset.Icc 1 N, ContDiff ℝ 1 (B j)) → (∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖B j x‖ ≤ M_A) →
        (∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖fderiv ℝ (B j) x‖ ≤ M_dA) →
        (∀ j ∈ Finset.Icc 1 N, ContDiff ℝ 1 (q (j + 1))) → (∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q (j + 1) x| ≤ M_q) →
        (∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖fderiv ℝ (q (j + 1)) x‖ ≤ M_dq) →
        (∀ j ∈ Finset.Icc 1 N, ContDiff ℝ 1 (p (j + 1))) → (∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |p (j + 1) x| ≤ M_q) →
        (∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖fderiv ℝ (p (j + 1)) x‖ ≤ M_dq) →
        (∀ j ∈ Finset.Icc 1 N, j < k → ∀ x ∈ closedBox3 L, A j x = B j x ∧ q (j + 1) x = p (j + 1) x) →
        HasWeakH1ConvDtNClose L N A B q p r (VanishesOffTopFace L) (VanishesOffBotFace L) δ →
        let u₀ : R3 → ℝ := topFaceHarm L 0 0
        let Qtilde : R3 → ℝ := fun x =>
          ((k : ℝ) + 1) * u₀ x ^ (k - 1) * (q (k + 1) x - p (k + 1) x) +
            ((k - 1 : ℕ) : ℝ) * u₀ x ^ (k - 2) * ⟪A k x - B k x, gradR3 u₀ x⟫
        ∀ φ : R3 → ℝ, ContDiff ℝ 1 φ → VanishesBoxBdryR L φ →
          (∀ j : Fin 3, |∫ x in boxSetND b3 L, (u₀ x ^ (k - 1) • (A k x - B k x)) j * φ x| ≤
            C * (Real.log (Real.log (1 / δ))) ^ (-(1 / 5 : ℝ)) * h1BoxNormSmooth L φ) ∧
          |∫ x in boxSetND b3 L, Qtilde x * φ x| ≤
            C * (Real.log (Real.log (Real.log (1 / δ)))) ^ (-(1 / 5 : ℝ)) * h1BoxNormSmooth L φ ∧
          |∫ x in boxSetND b3 L, u₀ x ^ k * (q (k + 1) x - p (k + 1) x) * φ x| ≤
            C * (Real.log (Real.log (Real.log (1 / δ)))) ^ (-(1 / 5 : ℝ)) * h1BoxNormSmooth L φ := by
  sorry

/-- **Theorem 7 (Concrete Non-Vacuous Disjoint Opposite-Face Witness with Nonzero Divergence):**
Exhibits `A₁(x) = ((1 + x₀)/2, 1/2, 1/2)` (with `div A₁ ≡ 1/2 ≠ 0` everywhere, non-vanishing on `∂Q₁`)
and `q₂ ≡ 1` vs `(0, 0)` on `Q₁` (`N = 1`), certifying all `C¹` bounds AND realizable small weak `H¹`
solutions on disjoint opposite faces `F_+ × F_-` with strictly unequal DtN pairings. -/
theorem concrete_disjointFace_nonlinear_convection_schrodinger_witness_3d :
    let L : ℝ := 1; let M_A : ℝ := 2; let M_dA : ℝ := 1; let M_q : ℝ := 1; let M_dq : ℝ := 1; let N : ℕ := 1
    let A1 : R3 → R3 := fun x => ((1 / 2 : ℝ) * (1 + x 0)) • b3 0 + (1 / 2 : ℝ) • b3 1 + (1 / 2 : ℝ) • b3 2
    let A : ℕ → R3 → R3 := fun k x => if k = 1 then A1 x else 0
    let B : ℕ → R3 → R3 := fun _ _ => 0
    let q : ℕ → R3 → ℝ := fun m _ => if m = 2 then 1 else 0
    let p : ℕ → R3 → ℝ := fun _ _ => 0
    (∀ j ∈ Finset.Icc 1 N, ContDiff ℝ 1 (A j) ∧ (∀ x ∈ closedBox3 L, ‖A j x‖ ≤ M_A) ∧
      (∀ x ∈ closedBox3 L, ‖fderiv ℝ (A j) x‖ ≤ M_dA)) ∧
    (∀ j ∈ Finset.Icc 1 N, ContDiff ℝ 1 (q (j + 1)) ∧ (∀ x ∈ closedBox3 L, |q (j + 1) x| ≤ M_q) ∧
      (∀ x ∈ closedBox3 L, ‖fderiv ℝ (q (j + 1)) x‖ ≤ M_dq)) ∧
    (∀ x : R3, dirDerivR b3 0 (fun y => A 1 y 0) x + dirDerivR b3 1 (fun y => A 1 y 1) x +
      dirDerivR b3 2 (fun y => A 1 y 2) x = 1 / 2) ∧
    (A 1 0 ≠ B 1 0 ∧ q 2 0 ≠ p 2 0) ∧
    ∃ (r : ℝ) (g h u₁ u₂ : R3 → ℝ) (U₁ U₂ H : H1Ambient L),
      0 < r ∧ ContDiff ℝ 2 g ∧ ContDiff ℝ 2 h ∧ VanishesOffTopFace L g ∧ VanishesOffBotFace L h ∧
      IsH1Jet L h H ∧
      IsWeakH1ConvSchrodSol L N A q g u₁ U₁ ∧ (∀ x ∈ closedBox3 L, |u₁ x| ≤ r) ∧
      IsWeakH1ConvSchrodSol L N B p g u₂ U₂ ∧ (∀ x ∈ closedBox3 L, |u₂ x| ≤ r) ∧
      convSchrodBilin L N A q u₁ U₁ H ≠ convSchrodBilin L N B p u₂ U₂ H := by
  sorry

end NonlinearConvectionSchrodingerCalderon3DChallenge
