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
import MathlibExt.Analysis.Scattering.NonlinearConvectionSchrodingerStability3D
import MathlibExt.Analysis.Scattering.PartialDataNonlinearConvectionStability3D
import MathlibExt.Analysis.Scattering.DisjointFaceNonlinearConvectionStability3D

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

section ConvBridge

private lemma inner_vec_ibpTestVec (v : EuclideanSpace ℝ (Fin 4))
    (φ : MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering.R3 → ℝ) (j : Fin 3)
    (x : MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering.R3) :
    ⟪v, MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.ibpTestVec φ j x⟫ =
      v 0 * MathlibExt.Analysis.Scattering.AnisotropicCalderon3D.gradVec φ x j +
      v j.succ * φ x := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  have h1 : (1 : Fin 4) = Fin.succ 0 := rfl
  have h2 : (2 : Fin 4) = Fin.succ 1 := rfl
  have h3 : (3 : Fin 4) = Fin.succ 2 := rfl
  simp only [star_trivial, dotProduct, Fin.sum_univ_four,
    MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.ibpTestVec, WithLp.ofLp_toLp, h1, h2, h3]
  fin_cases j <;> simp [Fin.succ] <;> ring

private lemma inner_ibpTestLp_eq (L : ℝ)
    (U : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L)
    (φ : MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering.R3 → ℝ)
    (hφ : ContDiff ℝ 2 φ) (j : Fin 3) :
    ⟪U, MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.ibpTestLp L φ
          (hφ.of_le (by norm_num)) j⟫ =
      ∫ x, ((U x : EuclideanSpace ℝ (Fin 4)) 0 *
            MathlibExt.Analysis.Scattering.AnisotropicCalderon3D.gradVec φ x j +
            (U x : EuclideanSpace ℝ (Fin 4)) j.succ * φ x)
        ∂(MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.μBox3 L) := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.memLp_two_μBox3_of_continuous L
    (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.continuous_ibpTestVec
      (hφ.of_le (by norm_num)) j)).coeFn_toLp] with x hx
  dsimp only [MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.ibpTestLp]
  rw [hx, inner_vec_ibpTestVec]

private lemma mem_H1Box3_iff (L : ℝ) (U : H1Ambient L) :
    U ∈ H1Box3 L ↔ U ∈ MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L := by
  let U' : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L := U
  constructor
  · intro hU φ hφ hb j; exact (inner_ibpTestLp_eq L U' φ hφ j).trans (hU φ hφ hb j)
  · intro hU φ hφ hb j; exact (inner_ibpTestLp_eq L U' φ hφ j).symm.trans (hU φ hφ hb j)

private lemma isH1Jet_embH1 {L : ℝ} (hL : 0 < L) {u : R3 → ℝ} (hu : ContDiff ℝ 1 u) :
    IsH1Jet L u (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL u hu).1 :=
  (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.memLp_two_μBox3_of_continuous L
    (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.continuous_jet4 hu)).coeFn_toLp

private lemma eq_embH1_of_isH1Jet {L : ℝ} (hL : 0 < L) {u : R3 → ℝ} (hu : ContDiff ℝ 1 u)
    {U : H1Ambient L} (hU : IsH1Jet L u U) :
    U = (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL u hu).1 :=
  Lp.ext (hU.trans (isH1Jet_embH1 hL hu).symm)

private lemma mem_closure_ext_h10Pre_iff {L : ℝ} (hL : 0 < L)
    (U : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L) :
    U ∈ closure (Subtype.val '' (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
        Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L))) ↔
      ∃ hU : U ∈ MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L,
        (⟨U, hU⟩ : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L) ∈
          MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H10Box3 L hL := by
  have hcl : closure (Subtype.val '' (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
        Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L))) =
      Subtype.val '' closure (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
        Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L)) := by
    apply Set.Subset.antisymm
    · have hclosed_img : IsClosed (Subtype.val '' closure
          (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
            Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L))) := by
        obtain ⟨t, ht_closed, ht_eq⟩ := isClosed_induced_iff.mp
          (isClosed_closure (s := (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
            Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L))))
        have himg_eq : Subtype.val '' closure
            (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
              Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L)) =
            t ∩ (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L :
              Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L)) := by
          rw [← ht_eq]; ext x; constructor
          · rintro ⟨⟨y, hy⟩, hyt, rfl⟩; exact ⟨hyt, hy⟩
          · rintro ⟨hxt, hx⟩; exact ⟨⟨x, hx⟩, hxt, rfl⟩
        rw [himg_eq]
        exact ht_closed.inter (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.isClosed_H1Box3 L)
      exact hclosed_img.closure_subset_iff.mpr (Set.image_mono subset_closure)
    · exact image_closure_subset_closure_image continuous_subtype_val
  rw [hcl]; constructor
  · rintro ⟨⟨V, hV⟩, hmem, rfl⟩; exact ⟨hV, hmem⟩
  · rintro ⟨hU, hmem⟩; exact ⟨⟨U, hU⟩, hmem, rfl⟩

private lemma mem_H10Box3_iff {L : ℝ} (hL : 0 < L) (U : H1Ambient L) :
    U ∈ H10Box3 L ↔
      ∃ hU : U ∈ MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L,
        (⟨U, hU⟩ : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L) ∈
          MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H10Box3 L hL := by
  let U' : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L := U
  have hset : ({ V : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L |
        ∃ (e : R3 → ℝ), ContDiff ℝ 2 e ∧ VanishesBoxBdryR L e ∧ IsH1Jet L e V }) =
      Subtype.val '' (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
        Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L)) := by
    ext V; constructor
    · rintro ⟨e, he, hb, hjet⟩
      refine ⟨MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL e (he.of_le (by norm_num)),
        ⟨e, he, hb, rfl⟩, (eq_embH1_of_isH1Jet hL (he.of_le (by norm_num)) hjet).symm⟩
    · rintro ⟨W, ⟨e, he, hb, rfl⟩, rfl⟩
      exact ⟨e, he, hb, isH1Jet_embH1 hL (he.of_le (by norm_num))⟩
  have hcl_eq : closure ({ V : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L |
        ∃ (e : R3 → ℝ), ContDiff ℝ 2 e ∧ VanishesBoxBdryR L e ∧ IsH1Jet L e V }) =
      closure (Subtype.val '' (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
        Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L))) :=
    congrArg closure hset
  have hiff : U' ∈ closure ({ V : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L |
        ∃ (e : R3 → ℝ), ContDiff ℝ 2 e ∧ VanishesBoxBdryR L e ∧ IsH1Jet L e V }) ↔
      ∃ hU : U' ∈ MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L,
        (⟨U', hU⟩ : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L) ∈
          MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H10Box3 L hL := by
    rw [hcl_eq]; exact mem_closure_ext_h10Pre_iff hL U'
  exact hiff

private lemma isWeakH1AnisoHarmonic_iff {L : ℝ} (hL : 0 < L) (A : AnisoMatR 3) (U : H1Ambient L) :
    IsWeakH1AnisoHarmonic L A U ↔
      ∃ hU : U ∈ MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L,
        ∀ e ∈ MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H10Box3 L hL,
          MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h1AnisoBilin L A ⟨U, hU⟩ e = 0 := by
  constructor
  · rintro ⟨hU, hharm⟩
    refine ⟨(mem_H1Box3_iff L U).mp hU, fun e he => hharm e.1 ((mem_H10Box3_iff hL e.1).mpr ⟨e.2, he⟩)⟩
  · rintro ⟨hU, hharm⟩
    refine ⟨(mem_H1Box3_iff L U).mpr hU, fun E hE => ?_⟩
    obtain ⟨hE1, hE0⟩ := (mem_H10Box3_iff hL E).mp hE
    exact hharm ⟨E, hE1⟩ hE0

private lemma cont_finset_sum {ι : Type*} (s : Finset ι) {f : ι → R3 → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma h1BoxNormSmooth_eq {L : ℝ} (hL : 0 < L) {φ : R3 → ℝ} (hφ : ContDiff ℝ 1 φ) :
    ‖MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL φ hφ‖ = h1BoxNormSmooth L φ := by
  rw [← Real.sqrt_sq (norm_nonneg _),
    MathlibExt.Analysis.Scattering.MagneticSchrodingerCalderon3D.h1_norm_sq_embH1 L hL φ hφ,
    h1BoxNormSmooth]
  congr 1
  refine integral_add ?_ ?_
  · exact ((hφ.continuous.pow 2).continuousOn.integrableOn_compact
      (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.isCompact_closedBox3 L)).mono_set
      (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.boxSetND_subset_closedBox3 L)
  · exact ((cont_finset_sum _ fun j _ =>
      ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const).pow 2).continuousOn.integrableOn_compact
      (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.isCompact_closedBox3 L)).mono_set
      (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.boxSetND_subset_closedBox3 L)

private lemma h1ValLp_coeFn' (L : ℝ)
    (u : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L) :
    (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h1ValLp L u : R3 → ℝ) =ᵐ[μBox3 L]
      fun x => (u.1 x : EuclideanSpace ℝ (Fin 4)) 0 := by
  filter_upwards [MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.valProjCLM.coeFn_compLp u.1] with x hx
  exact hx

private lemma h1GradLp_coeFn' (L : ℝ)
    (u : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L) :
    (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h1GradLp L u : R3 → R3) =ᵐ[μBox3 L]
      fun x => WithLp.toLp 2 (fun j : Fin 3 => (u.1 x : EuclideanSpace ℝ (Fin 4)) j.succ) := by
  filter_upwards [MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.gradProjCLM.coeFn_compLp u.1] with x hx
  change (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.gradProjCLM.compLp u.1 : R3 → R3) x = _
  rw [hx]
  ext j
  simp [MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.gradProjCLM]

private lemma convSchrodBilin_eq_inner {L : ℝ} {N : ℕ}
    {A : ℕ → R3 → R3} (hA_c : ∀ k ∈ Finset.Icc 1 N, Continuous (A k))
    {q : ℕ → R3 → ℝ} (hq_c : ∀ k ∈ Finset.Icc 1 N, Continuous (q (k + 1)))
    {u : R3 → ℝ} (hu : Continuous u)
    (U H : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L) :
    convSchrodBilin L N A q u U.1 H.1 =
      ⟪MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h1GradLp L U,
        MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h1GradLp L H⟫ +
      ⟪MathlibExt.Analysis.Scattering.NonlinearConvectionSchrodingerStability3D.dotLp L
          (convNonlinVec N A u)
          (MathlibExt.Analysis.Scattering.NonlinearConvectionSchrodingerStability3D.continuous_convNonlinVec hA_c hu)
          (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h1GradLp L U) +
        (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.memLp_two_μBox3_of_continuous L
          (MathlibExt.Analysis.Scattering.NonlinearConvectionSchrodingerStability3D.continuous_convNonlinReact hq_c hu)).toLp
          (convNonlinReact N q u),
        MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h1ValLp L H⟫ := by
  let vLp := MathlibExt.Analysis.Scattering.NonlinearConvectionSchrodingerStability3D.dotLp L
    (convNonlinVec N A u)
    (MathlibExt.Analysis.Scattering.NonlinearConvectionSchrodingerStability3D.continuous_convNonlinVec hA_c hu)
    (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h1GradLp L U)
  let rLp := (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.memLp_two_μBox3_of_continuous L
    (MathlibExt.Analysis.Scattering.NonlinearConvectionSchrodingerStability3D.continuous_convNonlinReact hq_c hu)).toLp
    (convNonlinReact N q u)
  have hv_ae : (vLp : R3 → ℝ) =ᵐ[μBox3 L]
      fun x => dotProduct (fun i : Fin 3 => convNonlinVec N A u x i)
        (fun j : Fin 3 => (U.1 x : EuclideanSpace ℝ (Fin 4)) j.succ) := by
    have hdot : (vLp : R3 → ℝ) =ᵐ[μBox3 L]
        fun x => ⟪convNonlinVec N A u x,
          (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h1GradLp L U : R3 → R3) x⟫ :=
      MathlibExt.Analysis.Scattering.NonlinearConvectionSchrodingerStability3D.dotLp_coeFn L
        (MathlibExt.Analysis.Scattering.NonlinearConvectionSchrodingerStability3D.continuous_convNonlinVec hA_c hu)
        (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h1GradLp L U)
    filter_upwards [hdot, h1GradLp_coeFn' L U] with x hv hU
    rw [hv, hU, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, mul_comm]
  have hr_ae : (rLp : R3 → ℝ) =ᵐ[μBox3 L] convNonlinReact N q u :=
    (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.memLp_two_μBox3_of_continuous L
      (MathlibExt.Analysis.Scattering.NonlinearConvectionSchrodingerStability3D.continuous_convNonlinReact hq_c hu)).coeFn_toLp
  have hs_ae : ((vLp + rLp : Lp ℝ 2 (μBox3 L)) : R3 → ℝ) =ᵐ[μBox3 L]
      fun x => dotProduct (fun i : Fin 3 => convNonlinVec N A u x i)
        (fun j : Fin 3 => (U.1 x : EuclideanSpace ℝ (Fin 4)) j.succ) + convNonlinReact N q u x := by
    filter_upwards [Lp.coeFn_add vLp rLp, hv_ae, hr_ae] with x hadd hv hr
    rw [hadd, Pi.add_apply, hv, hr]
  have h1 : ⟪MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h1GradLp L U,
      MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h1GradLp L H⟫ =
      ∫ x, dotProduct (fun i : Fin 3 => (U.1 x : EuclideanSpace ℝ (Fin 4)) i.succ)
        (fun j : Fin 3 => (H.1 x : EuclideanSpace ℝ (Fin 4)) j.succ) ∂(μBox3 L) := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [h1GradLp_coeFn' L U, h1GradLp_coeFn' L H] with x hU hH
    rw [hU, hH, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, mul_comm]
  have h2 : ⟪vLp + rLp, MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h1ValLp L H⟫ =
      ∫ x, (dotProduct (fun i : Fin 3 => convNonlinVec N A u x i)
          (fun j : Fin 3 => (U.1 x : EuclideanSpace ℝ (Fin 4)) j.succ) +
        convNonlinReact N q u x) * (H.1 x : EuclideanSpace ℝ (Fin 4)) 0 ∂(μBox3 L) := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hs_ae, h1ValLp_coeFn' L H] with x hs hH
    rw [hs, hH, RCLike.inner_apply, conj_trivial, mul_comm]
  have hi1 : Integrable (fun x => dotProduct (fun i : Fin 3 => (U.1 x : EuclideanSpace ℝ (Fin 4)) i.succ)
      (fun j : Fin 3 => (H.1 x : EuclideanSpace ℝ (Fin 4)) j.succ)) (μBox3 L) := by
    refine (MeasureTheory.L2.integrable_inner (𝕜 := ℝ)
      (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h1GradLp L U)
      (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h1GradLp L H)).congr ?_
    filter_upwards [h1GradLp_coeFn' L U, h1GradLp_coeFn' L H] with x hU hH
    rw [hU, hH, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, mul_comm]
  have hi2 : Integrable (fun x => (dotProduct (fun i : Fin 3 => convNonlinVec N A u x i)
        (fun j : Fin 3 => (U.1 x : EuclideanSpace ℝ (Fin 4)) j.succ) +
      convNonlinReact N q u x) * (H.1 x : EuclideanSpace ℝ (Fin 4)) 0) (μBox3 L) := by
    refine (MeasureTheory.L2.integrable_inner (𝕜 := ℝ) (vLp + rLp)
      (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h1ValLp L H)).congr ?_
    filter_upwards [hs_ae, h1ValLp_coeFn' L H] with x hs hH
    rw [hs, hH, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [h1, h2, ← integral_add hi1 hi2]
  rfl

private lemma weakConvSchrodSol_isSol {L M_A M_q : ℝ} (hL : 0 < L) (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q) (N : ℕ)
    {A : ℕ → R3 → R3} (hA_c : ∀ k ∈ Finset.Icc 1 N, Continuous (A k))
    (hA_b : ∀ k ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖A k x‖ ≤ M_A)
    {q : ℕ → R3 → ℝ} (hq_c : ∀ k ∈ Finset.Icc 1 N, Continuous (q (k + 1)))
    (hq_b : ∀ k ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q (k + 1) x| ≤ M_q)
    {g : R3 → ℝ} (hg : ContDiff ℝ 2 g)
    (hsm : MathlibExt.Analysis.Scattering.NonlinearConvectionSchrodingerStability3D.harmLiftC1Norm hL g hg ≤
      MathlibExt.Analysis.Scattering.NonlinearConvectionSchrodingerStability3D.convSchrodRadius L M_A M_q N) :
    let u := MathlibExt.Analysis.Scattering.NonlinearConvectionSchrodingerStability3D.weakConvSchrodSolC
      hL hMA hMq N hA_c hA_b hq_c hq_b hg hsm
    let U := MathlibExt.Analysis.Scattering.NonlinearConvectionSchrodingerStability3D.weakConvSchrodSolH1
      hL hMA hMq N hA_c hA_b hq_c hq_b hg hsm
    IsWeakH1ConvSchrodSol L N A q g u U.1 ∧
    (∀ x ∈ closedBox3 L, |u x| ≤
      2 * MathlibExt.Analysis.Scattering.NonlinearConvectionSchrodingerStability3D.convSchrodRadius L M_A M_q N) ∧
    (∀ H : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L,
      convSchrodBilin L N A q u U.1 H.1 =
        MathlibExt.Analysis.Scattering.NonlinearConvectionSchrodingerStability3D.weakConvSchrodDtN
          hL hMA hMq N hA_c hA_b hq_c hq_b hg hsm H) := by
  intro u U
  let fStar := MathlibExt.Analysis.Scattering.NonlinearConvectionSchrodingerStability3D.weakConvSchrodSolF
    hL hMA hMq N hA_c hA_b hq_c hq_b hg hsm
  have hu_c : Continuous u :=
    (MathlibExt.Analysis.Scattering.SemilinearCalderon3D.continuous_weakHarmLiftC hL hg).add
      (MathlibExt.Analysis.Scattering.NonlinearConvectionSchrodingerStability3D.continuous_greenC_L2 hL fStar)
  have hlap_c : Continuous (MathlibExt.Analysis.Scattering.SemilinearCalderon3D.laplacianR g) :=
    MathlibExt.Analysis.Scattering.SemilinearCalderon3D.continuous_laplacianR_of_contDiff2 hg
  have hae : (fun x => (U.1 x : EuclideanSpace ℝ (Fin 4)) 0) =ᵐ[μBox3 L] u := by
    have hvalU : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h1ValLp L U =
        (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h1ValLp L
          (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL g (hg.of_le (by norm_num))) +
        (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.memLp_two_μBox3_of_continuous L
          (MathlibExt.Analysis.Scattering.SemilinearCalderon3D.continuous_dirichletGreenC hL hlap_c)).toLp
          (MathlibExt.Analysis.Scattering.SemilinearCalderon3D.dirichletGreenC L
            (MathlibExt.Analysis.Scattering.SemilinearCalderon3D.laplacianR g))) +
        (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.memLp_two_μBox3_of_continuous L
          (MathlibExt.Analysis.Scattering.NonlinearConvectionSchrodingerStability3D.continuous_greenC_L2 hL fStar)).toLp
          (MathlibExt.Analysis.Scattering.NonlinearConvectionSchrodingerStability3D.greenC_L2 hL fStar) := by
      change MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h1ValLp L
        ((MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL g (hg.of_le (by norm_num)) +
          (MathlibExt.Analysis.Scattering.SemilinearCalderon3D.dirichletGreenH10 hL
            (MathlibExt.Analysis.Scattering.SemilinearCalderon3D.laplacianR g)).1) +
          (MathlibExt.Analysis.Scattering.NonlinearConvectionSchrodingerStability3D.greenH10_L2 hL fStar).1) = _
      rw [map_add, map_add,
        MathlibExt.Analysis.Scattering.SemilinearCalderon3D.h1ValLp_dirichletGreenH10_eq hL hlap_c,
        MathlibExt.Analysis.Scattering.NonlinearConvectionSchrodingerStability3D.h1ValLp_greenH10_L2_eq hL fStar]
    have hg_ae : (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h1ValLp L
        (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL g (hg.of_le (by norm_num))) : R3 → ℝ) =ᵐ[μBox3 L] g := by
      filter_upwards [h1ValLp_coeFn' L (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL g (hg.of_le (by norm_num))),
        isH1Jet_embH1 hL (hg.of_le (by norm_num))] with x h1 h2
      rw [h1]; exact congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) h2
    have hadd1 := Lp.coeFn_add
      (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h1ValLp L
        (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL g (hg.of_le (by norm_num))) +
       (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.memLp_two_μBox3_of_continuous L
        (MathlibExt.Analysis.Scattering.SemilinearCalderon3D.continuous_dirichletGreenC hL hlap_c)).toLp
        (MathlibExt.Analysis.Scattering.SemilinearCalderon3D.dirichletGreenC L
          (MathlibExt.Analysis.Scattering.SemilinearCalderon3D.laplacianR g)))
      ((MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.memLp_two_μBox3_of_continuous L
        (MathlibExt.Analysis.Scattering.NonlinearConvectionSchrodingerStability3D.continuous_greenC_L2 hL fStar)).toLp
        (MathlibExt.Analysis.Scattering.NonlinearConvectionSchrodingerStability3D.greenC_L2 hL fStar))
    have hadd2 := Lp.coeFn_add
      (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h1ValLp L
        (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL g (hg.of_le (by norm_num))))
      ((MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.memLp_two_μBox3_of_continuous L
        (MathlibExt.Analysis.Scattering.SemilinearCalderon3D.continuous_dirichletGreenC hL hlap_c)).toLp
        (MathlibExt.Analysis.Scattering.SemilinearCalderon3D.dirichletGreenC L
          (MathlibExt.Analysis.Scattering.SemilinearCalderon3D.laplacianR g)))
    filter_upwards [h1ValLp_coeFn' L U,
      (by rw [← hvalU] at hadd1; exact hadd1), hadd2, hg_ae,
      (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.memLp_two_μBox3_of_continuous L
        (MathlibExt.Analysis.Scattering.SemilinearCalderon3D.continuous_dirichletGreenC hL hlap_c)).coeFn_toLp,
      (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.memLp_two_μBox3_of_continuous L
        (MathlibExt.Analysis.Scattering.NonlinearConvectionSchrodingerStability3D.continuous_greenC_L2 hL fStar)).coeFn_toLp]
      with x hxU hx1 hx2 hxg hxlap hxf
    rw [← hxU, hx1, Pi.add_apply, hx2, Pi.add_apply, hxg, hxlap, hxf]
    rfl
  have hbilin : ∀ H : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L,
      convSchrodBilin L N A q u U.1 H.1 =
        MathlibExt.Analysis.Scattering.NonlinearConvectionSchrodingerStability3D.weakConvSchrodDtN
          hL hMA hMq N hA_c hA_b hq_c hq_b hg hsm H := fun H => by
    unfold MathlibExt.Analysis.Scattering.NonlinearConvectionSchrodingerStability3D.weakConvSchrodDtN
    have hfeq := MathlibExt.Analysis.Scattering.NonlinearConvectionSchrodingerStability3D.weakConvSchrodSolF_eq
      hL hMA hMq N hA_c hA_b hq_c hq_b hg hsm
    rw [convSchrodBilin_eq_inner hA_c hq_c hu_c U H]
    conv_rhs => rw [hfeq]
    unfold MathlibExt.Analysis.Scattering.NonlinearConvectionSchrodingerStability3D.convOp
    dsimp only
    rw [inner_neg_left, sub_neg_eq_add]
    rfl
  refine ⟨⟨hu_c, (mem_H1Box3_iff L U.1).mpr U.2, hae, ?_, ?_⟩, ?_, hbilin⟩
  · intro G hG
    rw [eq_embH1_of_isH1Jet hL (hg.of_le (by norm_num)) hG]
    exact (mem_H10Box3_iff hL _).mpr
      ⟨(U - MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL g (hg.of_le (by norm_num))).2,
       MathlibExt.Analysis.Scattering.NonlinearConvectionSchrodingerStability3D.weakConvSchrodSolH1_sub_mem
         hL hMA hMq N hA_c hA_b hq_c hq_b hg hsm⟩
  · intro E hE
    obtain ⟨hE1, hE0⟩ := (mem_H10Box3_iff hL E).mp hE
    rw [hbilin ⟨E, hE1⟩]
    exact MathlibExt.Analysis.Scattering.NonlinearConvectionSchrodingerStability3D.weakConvSchrodSolH1_weak_pde
      hL hMA hMq N hA_c hA_b hq_c hq_b hg hsm ⟨⟨E, hE1⟩, hE0⟩
  · intro x hx
    have h1 := MathlibExt.Analysis.Scattering.NonlinearConvectionSchrodingerStability3D.abs_weakHarmLiftC_le_harmLiftC1Norm
      hL hg hx
    have h2 : |MathlibExt.Analysis.Scattering.NonlinearConvectionSchrodingerStability3D.greenC_L2 hL fStar x| ≤
        MathlibExt.Analysis.Scattering.NonlinearConvectionSchrodingerStability3D.convGreenConst L * ‖fStar‖ :=
      (MathlibExt.Analysis.Scattering.NonlinearConvectionSchrodingerStability3D.abs_greenC_L2_le hL fStar x).trans
        (mul_le_mul_of_nonneg_right
          (MathlibExt.Analysis.Scattering.NonlinearConvectionSchrodingerStability3D.dirGreenLinfConst_le_convGreenConst L)
          (norm_nonneg _))
    have h3 : MathlibExt.Analysis.Scattering.NonlinearConvectionSchrodingerStability3D.convGreenConst L * ‖fStar‖ ≤
        MathlibExt.Analysis.Scattering.NonlinearConvectionSchrodingerStability3D.harmLiftC1Norm hL g hg / 2 := by
      have hCG := MathlibExt.Analysis.Scattering.NonlinearConvectionSchrodingerStability3D.convGreenConst_pos L
      have hfbd := MathlibExt.Analysis.Scattering.NonlinearConvectionSchrodingerStability3D.weakConvSchrodSolF_norm_le
        hL hMA hMq N hA_c hA_b hq_c hq_b hg hsm
      calc MathlibExt.Analysis.Scattering.NonlinearConvectionSchrodingerStability3D.convGreenConst L * ‖fStar‖
          ≤ MathlibExt.Analysis.Scattering.NonlinearConvectionSchrodingerStability3D.convGreenConst L *
              (MathlibExt.Analysis.Scattering.NonlinearConvectionSchrodingerStability3D.harmLiftC1Norm hL g hg /
                (2 * MathlibExt.Analysis.Scattering.NonlinearConvectionSchrodingerStability3D.convGreenConst L)) :=
            mul_le_mul_of_nonneg_left hfbd hCG.le
        _ = MathlibExt.Analysis.Scattering.NonlinearConvectionSchrodingerStability3D.harmLiftC1Norm hL g hg / 2 := by
            field_simp [hCG.ne']
    have hrad_pos := MathlibExt.Analysis.Scattering.NonlinearConvectionSchrodingerStability3D.convSchrodRadius_pos
      (L := L) hMA hMq N
    have htri := abs_add_le
      (MathlibExt.Analysis.Scattering.SemilinearCalderon3D.weakHarmLiftC L g x)
      (MathlibExt.Analysis.Scattering.NonlinearConvectionSchrodingerStability3D.greenC_L2 hL fStar x)
    change |MathlibExt.Analysis.Scattering.SemilinearCalderon3D.weakHarmLiftC L g x +
      MathlibExt.Analysis.Scattering.NonlinearConvectionSchrodingerStability3D.greenC_L2 hL fStar x| ≤ _
    linarith

private lemma dtn_of_close {L M_A M_q δ : ℝ} (hL : 0 < L) (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q) (N : ℕ)
    {A B : ℕ → R3 → R3} {q p : ℕ → R3 → ℝ}
    (hA_c : ∀ j ∈ Finset.Icc 1 N, Continuous (A j)) (hA_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖A j x‖ ≤ M_A)
    (hB_c : ∀ j ∈ Finset.Icc 1 N, Continuous (B j)) (hB_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖B j x‖ ≤ M_A)
    (hq_c : ∀ j ∈ Finset.Icc 1 N, Continuous (q (j + 1))) (hq_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q (j + 1) x| ≤ M_q)
    (hp_c : ∀ j ∈ Finset.Icc 1 N, Continuous (p (j + 1))) (hp_b : ∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |p (j + 1) x| ≤ M_q)
    {P_D P_N : (R3 → ℝ) → Prop}
    (hcl : HasWeakH1ConvDtNClose L N A B q p
      (2 * MathlibExt.Analysis.Scattering.NonlinearConvectionSchrodingerStability3D.convSchrodRadius L M_A M_q N)
      P_D P_N δ)
    (g : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hgP : P_D g)
    (hsm : MathlibExt.Analysis.Scattering.NonlinearConvectionSchrodingerStability3D.harmLiftC1Norm hL g hg ≤
      MathlibExt.Analysis.Scattering.NonlinearConvectionSchrodingerStability3D.convSchrodRadius L M_A M_q N)
    (h : R3 → ℝ) (hh : ContDiff ℝ 2 h) (hhP : P_N h) :
    |MathlibExt.Analysis.Scattering.NonlinearConvectionSchrodingerStability3D.weakConvSchrodDtN
        hL hMA hMq N hA_c hA_b hq_c hq_b hg hsm
        (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL h (hh.of_le (by norm_num))) -
      MathlibExt.Analysis.Scattering.NonlinearConvectionSchrodingerStability3D.weakConvSchrodDtN
        hL hMA hMq N hB_c hB_b hp_c hp_b hg hsm
        (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL h (hh.of_le (by norm_num)))| ≤
      δ * ‖MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL h (hh.of_le (by norm_num))‖ := by
  obtain ⟨hsA, hbA, hdA⟩ := weakConvSchrodSol_isSol hL hMA hMq N hA_c hA_b hq_c hq_b hg hsm
  obtain ⟨hsB, hbB, hdB⟩ := weakConvSchrodSol_isSol hL hMA hMq N hB_c hB_b hp_c hp_b hg hsm
  have hraw := hcl g h hg hh hgP hhP _ _ _ _
    (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL h (hh.of_le (by norm_num))).1
    (isH1Jet_embH1 hL (hh.of_le (by norm_num))) hsA hbA hsB hbB
  rw [hdA, hdB, ← h1BoxNormSmooth_eq hL (hh.of_le (by norm_num))] at hraw
  exact hraw

end ConvBridge

theorem nonlinear_convection_schrodinger_uniqueness_3d {L M_A M_q : ℝ} (hL : 0 < L)
    (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q) (N : ℕ) :
    ∃ r : ℝ, 0 < r ∧ ∀ (A B : ℕ → R3 → R3) (q p : ℕ → R3 → ℝ),
      (∀ j ∈ Finset.Icc 1 N, Continuous (A j)) → (∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖A j x‖ ≤ M_A) →
      (∀ j ∈ Finset.Icc 1 N, Continuous (B j)) → (∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖B j x‖ ≤ M_A) →
      (∀ j ∈ Finset.Icc 1 N, Continuous (q (j + 1))) → (∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q (j + 1) x| ≤ M_q) →
      (∀ j ∈ Finset.Icc 1 N, Continuous (p (j + 1))) → (∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |p (j + 1) x| ≤ M_q) →
      HasWeakH1ConvDtNClose L N A B q p r (fun _ => True) (fun _ => True) 0 →
      ∀ k ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, A k x = B k x ∧ q (k + 1) x = p (k + 1) x := by
  refine ⟨2 * MathlibExt.Analysis.Scattering.NonlinearConvectionSchrodingerStability3D.convSchrodRadius L M_A M_q N,
    mul_pos two_pos (MathlibExt.Analysis.Scattering.NonlinearConvectionSchrodingerStability3D.convSchrodRadius_pos hMA hMq N), ?_⟩
  intro A B q p hA_c hA_b hB_c hB_b hq_c hq_b hp_c hp_b hcl
  exact MathlibExt.Analysis.Scattering.NonlinearConvectionSchrodingerStability3D.nonlinear_convection_schrodinger_uniqueness_3D
    hL hMA hMq N hA_c hA_b hB_c hB_b hq_c hq_b hp_c hp_b fun g hg hsm h hh => by
      have h0 := dtn_of_close hL hMA hMq N hA_c hA_b hB_c hB_b hq_c hq_b hp_c hp_b hcl g hg trivial hsm h hh trivial
      rw [zero_mul] at h0
      exact sub_eq_zero.mp (abs_nonpos_iff.mp h0)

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
  refine ⟨2 * MathlibExt.Analysis.Scattering.NonlinearConvectionSchrodingerStability3D.convSchrodRadius L M_A M_q N,
    MathlibExt.Analysis.Scattering.NonlinearConvectionSchrodingerStability3D.convLogStabConst L M_A M_q N k,
    mul_pos two_pos (MathlibExt.Analysis.Scattering.NonlinearConvectionSchrodingerStability3D.convSchrodRadius_pos hMA hMq N),
    MathlibExt.Analysis.Scattering.NonlinearConvectionSchrodingerStability3D.convLogStabConst_pos hL hMA hMq N k, ?_⟩
  intro δ hδ hδ3 A B q p hA_c hA_b hB_c hB_b hq_c hq_b hp_c hp_b heq hcl φ hφ hφb
  have hst := MathlibExt.Analysis.Scattering.NonlinearConvectionSchrodingerStability3D.nonlinear_convection_schrodinger_log_Hminus1_stability_3D
    hL hMA hMq hδ hδ3 N hk hA_c hA_b hB_c hB_b hq_c hq_b hp_c hp_b
    (fun j h1 hlt x hx => (heq j h1 hlt x hx).1)
    (fun j h1 hlt x hx => (heq j h1 hlt x hx).2)
    (fun g hg hsm h hh => dtn_of_close hL hMA hMq N hA_c hA_b hB_c hB_b hq_c hq_b hp_c hp_b hcl g hg trivial hsm h hh trivial)
    hφ hφb
  rw [h1BoxNormSmooth_eq hL hφ] at hst
  exact hst

theorem partialData_nonlinear_convection_schrodinger_uniqueness_3d {L M_A M_q : ℝ} (hL : 0 < L)
    (hMA : 0 ≤ M_A) (hMq : 0 ≤ M_q) (N : ℕ) :
    ∃ r : ℝ, 0 < r ∧ ∀ (A B : ℕ → R3 → R3) (q p : ℕ → R3 → ℝ),
      (∀ j ∈ Finset.Icc 1 N, Continuous (A j)) → (∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖A j x‖ ≤ M_A) →
      (∀ j ∈ Finset.Icc 1 N, Continuous (B j)) → (∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, ‖B j x‖ ≤ M_A) →
      (∀ j ∈ Finset.Icc 1 N, Continuous (q (j + 1))) → (∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |q (j + 1) x| ≤ M_q) →
      (∀ j ∈ Finset.Icc 1 N, Continuous (p (j + 1))) → (∀ j ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, |p (j + 1) x| ≤ M_q) →
      HasWeakH1ConvDtNClose L N A B q p r (VanishesInaccFace L) (VanishesInaccFace L) 0 →
      ∀ k ∈ Finset.Icc 1 N, ∀ x ∈ closedBox3 L, A k x = B k x ∧ q (k + 1) x = p (k + 1) x := by
  refine ⟨2 * MathlibExt.Analysis.Scattering.NonlinearConvectionSchrodingerStability3D.convSchrodRadius L M_A M_q N,
    mul_pos two_pos (MathlibExt.Analysis.Scattering.NonlinearConvectionSchrodingerStability3D.convSchrodRadius_pos hMA hMq N), ?_⟩
  intro A B q p hA_c hA_b hB_c hB_b hq_c hq_b hp_c hp_b hcl
  exact MathlibExt.Analysis.Scattering.PartialDataNonlinearConvectionStability3D.partialData_nonlinear_convection_schrodinger_uniqueness_3D
    hL hMA hMq N hA_c hA_b hB_c hB_b hq_c hq_b hp_c hp_b fun g hg hvg hsm h hh hvh => by
      have h0 := dtn_of_close hL hMA hMq N hA_c hA_b hB_c hB_b hq_c hq_b hp_c hp_b hcl g hg hvg hsm h hh hvh
      rw [zero_mul] at h0
      exact sub_eq_zero.mp (abs_nonpos_iff.mp h0)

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
  refine ⟨2 * MathlibExt.Analysis.Scattering.NonlinearConvectionSchrodingerStability3D.convSchrodRadius L M_A M_q N,
    MathlibExt.Analysis.Scattering.PartialDataNonlinearConvectionStability3D.pdConvInteriorLogStabConst L η M_A M_q N k,
    mul_pos two_pos (MathlibExt.Analysis.Scattering.NonlinearConvectionSchrodingerStability3D.convSchrodRadius_pos hMA hMq N),
    MathlibExt.Analysis.Scattering.PartialDataNonlinearConvectionStability3D.pdConvInteriorLogStabConst_pos hL hη hMA hMq N k, ?_⟩
  intro δ hδ hδ3 A B q p hA_c hA_b hB_c hB_b hq_c hq_b hp_c hp_b heq hcl φ hφ hφb hφe
  have hst := MathlibExt.Analysis.Scattering.PartialDataNonlinearConvectionStability3D.partialData_nonlinear_convection_schrodinger_interior_log_Hminus1_stability_3D
    hL hη hηL hMA hMq hδ hδ3 N hk hA_c hA_b hB_c hB_b hq_c hq_b hp_c hp_b
    (fun j h1 hlt x hx => (heq j h1 hlt x hx).1)
    (fun j h1 hlt x hx => (heq j h1 hlt x hx).2)
    (fun g hg hvg hsm h hh hvh => dtn_of_close hL hMA hMq N hA_c hA_b hB_c hB_b hq_c hq_b hp_c hp_b hcl g hg hvg hsm h hh hvh)
    hφ hφb hφe
  rw [h1BoxNormSmooth_eq hL hφ] at hst
  exact hst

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
  refine ⟨2 * MathlibExt.Analysis.Scattering.NonlinearConvectionSchrodingerStability3D.convSchrodRadius L M_A M_q N,
    mul_pos two_pos (MathlibExt.Analysis.Scattering.NonlinearConvectionSchrodingerStability3D.convSchrodRadius_pos hMA hMq N), ?_⟩
  intro A B q p hA_cd hA_b hdA_b hB_cd hB_b hdB_b hq_cd hq_b hdq_b hp_cd hp_b hdp_b hcl
  exact MathlibExt.Analysis.Scattering.DisjointFaceNonlinearConvectionStability3D.disjointFace_nonlinear_convection_schrodinger_uniqueness_3D
    hL hMA hMdA hMq hMdq N hA_cd hA_b hdA_b hB_cd hB_b hdB_b hq_cd hq_b hdq_b hp_cd hp_b hdp_b
    fun g hg hvg hsm h hh hvh => by
      have h0 := dtn_of_close hL hMA hMq N
        (fun j hj => (hA_cd j hj).continuous) hA_b (fun j hj => (hB_cd j hj).continuous) hB_b
        (fun j hj => (hq_cd j hj).continuous) hq_b (fun j hj => (hp_cd j hj).continuous) hp_b
        hcl g hg hvg hsm h hh hvh
      rw [zero_mul] at h0
      exact sub_eq_zero.mp (abs_nonpos_iff.mp h0)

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
  let C1 := MathlibExt.Analysis.Scattering.DisjointFaceNonlinearConvectionStability3D.dfConvDoubleLogConst L M_A M_dA M_q N k
  let C2 := MathlibExt.Analysis.Scattering.DisjointFaceNonlinearConvectionStability3D.dfQtildeTripleLogConst L M_A M_dA M_q M_dq N k
  let C3 := MathlibExt.Analysis.Scattering.DisjointFaceNonlinearConvectionStability3D.dfReactTripleLogConst L M_A M_dA M_q M_dq N k
  let C := max C1 (max C2 C3)
  have hC1 : 0 < C1 :=
    MathlibExt.Analysis.Scattering.DisjointFaceNonlinearConvectionStability3D.dfConvDoubleLogConst_pos hL hMA hMdA hMq N k
  have hC : 0 < C := lt_of_lt_of_le hC1 (le_max_left _ _)
  refine ⟨2 * MathlibExt.Analysis.Scattering.NonlinearConvectionSchrodingerStability3D.convSchrodRadius L M_A M_q N,
    C,
    mul_pos two_pos (MathlibExt.Analysis.Scattering.NonlinearConvectionSchrodingerStability3D.convSchrodRadius_pos hMA hMq N),
    hC, ?_⟩
  intro δ hδ hδ27 A B q p hA_cd hA_b hdA_b hB_cd hB_b hdB_b hq_cd hq_b hdq_b hp_cd hp_b hdp_b heq hcl
  intro u₀ Qtilde φ hφ hφb
  obtain ⟨hst1, hst2, hst3⟩ :=
    MathlibExt.Analysis.Scattering.DisjointFaceNonlinearConvectionStability3D.disjointFace_nonlinear_convection_schrodinger_stability_3D
      hL hMA hMdA hMq hMdq hδ hδ27 N hk hA_cd hA_b hdA_b hB_cd hB_b hdB_b hq_cd hq_b hdq_b hp_cd hp_b hdp_b
      (fun j hj hlt x hx => (heq j hj hlt x hx).1)
      (fun j hj hlt x hx => (heq j hj hlt x hx).2)
      (fun g hg hvg hsm h hh hvh => dtn_of_close hL hMA hMq N
        (fun j hj => (hA_cd j hj).continuous) hA_b (fun j hj => (hB_cd j hj).continuous) hB_b
        (fun j hj => (hq_cd j hj).continuous) hq_b (fun j hj => (hp_cd j hj).continuous) hp_b
        hcl g hg hvg hsm h hh hvh)
  have hnorm_nn : 0 ≤ h1BoxNormSmooth L φ := Real.sqrt_nonneg _
  have h1d_ge : Real.exp 27 ≤ 1 / δ := by
    rw [le_div_iff₀ hδ]
    calc Real.exp 27 * δ ≤ Real.exp 27 * Real.exp (-27) :=
          mul_le_mul_of_nonneg_left hδ27 (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  have hlog1 : 27 ≤ Real.log (1 / δ) := by
    have := Real.log_le_log (Real.exp_pos 27) h1d_ge
    rwa [Real.log_exp] at this
  have hlog2_pos : 0 < Real.log (Real.log (1 / δ)) := by
    have : (1 : ℝ) < Real.log (1 / δ) := by linarith
    exact Real.log_pos this
  have hlog3_pos : 0 < Real.log (Real.log (Real.log (1 / δ))) := by
    have he3 : Real.exp 3 ≤ 27 := by
      have he1 : Real.exp 1 ≤ 3 := le_of_lt Real.exp_one_lt_d9 |>.trans (by norm_num)
      have h3 : (Real.exp 1) ^ (3 : ℕ) ≤ (3 : ℝ) ^ (3 : ℕ) :=
        pow_le_pow_left₀ (Real.exp_pos 1).le he1 3
      rw [← Real.exp_nat_mul] at h3
      norm_num at h3
      exact h3
    have hlog2_ge : 3 ≤ Real.log (Real.log (1 / δ)) := by
      have := Real.log_le_log (Real.exp_pos 3) (he3.trans hlog1)
      rwa [Real.log_exp] at this
    exact Real.log_pos (by linarith)
  have hT_nn : 0 ≤ (Real.log (Real.log (1 / δ))) ^ (-(1 / 5 : ℝ)) :=
    (Real.rpow_pos_of_pos hlog2_pos _).le
  have hU_nn : 0 ≤ (Real.log (Real.log (Real.log (1 / δ)))) ^ (-(1 / 5 : ℝ)) :=
    (Real.rpow_pos_of_pos hlog3_pos _).le
  refine ⟨fun j => ?_, ?_, ?_⟩
  · have h := hst1 j hφ hφb
    rw [h1BoxNormSmooth_eq hL hφ] at h
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hT_nn) hnorm_nn)
  · have h := hst2 hφ hφb
    rw [h1BoxNormSmooth_eq hL hφ] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hU_nn) hnorm_nn)
  · have h := hst3 hφ hφb
    rw [h1BoxNormSmooth_eq hL hφ] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hU_nn) hnorm_nn)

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
  intro L M_A M_dA M_q M_dq N A1 A B q p
  obtain ⟨hA_cd, hA_b, hdA_b, hB_cd, hB_b, _, hq_cd, hq_b, hdq_b, hp_cd, hp_b, _,
    hdiv, _, hne, g, hg, hvg, hsm, h, hh, hvh, hdtne⟩ :=
    MathlibExt.Analysis.Scattering.DisjointFaceNonlinearConvectionStability3D.concrete_disjointFace_nonlinear_convection_schrodinger_stability_witness_3D
  obtain ⟨hs1, hb1, hd1⟩ := weakConvSchrodSol_isSol (L := L) (A := A) (q := q)
    zero_lt_one (by norm_num : (0 : ℝ) ≤ M_A) zero_le_one N
    (fun j hj => (hA_cd j hj).continuous) hA_b (fun j hj => (hq_cd j hj).continuous) hq_b hg hsm
  obtain ⟨hs2, hb2, hd2⟩ := weakConvSchrodSol_isSol (L := L) (A := B) (q := p)
    zero_lt_one (by norm_num : (0 : ℝ) ≤ M_A) zero_le_one N
    (fun j hj => (hB_cd j hj).continuous) hB_b (fun j hj => (hp_cd j hj).continuous) hp_b hg hsm
  refine ⟨fun j hj => ⟨hA_cd j hj, hA_b j hj, hdA_b j hj⟩,
    fun j hj => ⟨hq_cd j hj, hq_b j hj, hdq_b j hj⟩,
    hdiv, hne,
    2 * MathlibExt.Analysis.Scattering.NonlinearConvectionSchrodingerStability3D.convSchrodRadius L M_A M_q N,
    g, h, _, _, _, _,
    (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L zero_lt_one h (hh.of_le (by norm_num))).1,
    mul_pos two_pos (MathlibExt.Analysis.Scattering.NonlinearConvectionSchrodingerStability3D.convSchrodRadius_pos
      (L := L) (by norm_num : (0 : ℝ) ≤ M_A) zero_le_one N),
    hg, hh, hvg, hvh, isH1Jet_embH1 zero_lt_one (hh.of_le (by norm_num)),
    hs1, hb1, hs2, hb2, ?_⟩
  rw [hd1, hd2]
  exact hdtne

end NonlinearConvectionSchrodingerCalderon3DChallenge
