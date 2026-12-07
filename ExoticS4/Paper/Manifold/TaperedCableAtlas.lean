import ExoticS4.Paper.Manifold.CableTaper
import ExoticS4.Paper.Manifold.BarFourModel
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Prod.Basic

/-!
# Smooth charts of the tapered cable attachment

The two weighted coordinates give smooth open embeddings of the common end
parameters into the filled core. On the cylinder their normal coordinates
are the negative and positive height, respectively (X l.619–623).
-/

open Set Topology
open scoped Manifold ContDiff

namespace ExoticS4.KnotBar.CableBar

noncomputable section

attribute [local instance] finrank_real_complex_fact'

/-- The native smooth model for a cable section times an open real interval. -/
abbrev cylinderModel := ((𝓘(ℝ, ℂ)).prod (𝓡 1)).prod 𝓘(ℝ)

private abbrev coreModel := 𝓘(ℝ, ℂ × ℂ)

private abbrev heightOpen : TopologicalSpace.Opens ℝ := ⟨Height, isOpen_Ioo⟩

instance : ChartedSpace ℝ Height := inferInstanceAs (ChartedSpace ℝ heightOpen)

instance : IsManifold 𝓘(ℝ) ∞ Height := inferInstanceAs (IsManifold 𝓘(ℝ) ∞ heightOpen)

/-- The reparametrized B collar is a local diffeomorphism into the actual filled core. -/
theorem taperedLeft_isLocalDiffeomorph :
    IsLocalDiffeomorph cylinderModel coreModel ∞ taperedEndCollars.left := by
  let e : PartialDiffeomorph coreModel coreModel (ℂ × ℂ) OSpace ∞ :=
    ⟨seamSixChart.symm.toPartialEquiv, seamSixChart.open_target, seamSixChart.open_source,
      seamSixChart_smooth.2, seamSixChart_smooth.1⟩
  let U : TopologicalSpace.Opens (ℂ × ℂ) := ⟨seamSixSet, isOpen_seamSixSet⟩
  intro p
  let q := seamSixProductDiffeomorph.symm (matchedLeftDiffeomorph.symm p)
  have hq : q.val ∈ e.source := by
    change q.val ∈ seamSixChart.target
    rw [seamSixChart_target_eq]
    exact q.property
  exact (((matchedLeftDiffeomorph.symm.isLocalDiffeomorph p).comp (hg :=
    seamSixProductDiffeomorph.symm.isLocalDiffeomorph _)).comp (hg :=
    TauCeti.isLocalDiffeomorph_subtype_val (U := U) q)).comp (hg :=
      e.isLocalDiffeomorphAt _ _ _ hq)

/-- The tapered C collar is a local diffeomorphism, including on the exceptional axis. -/
theorem taperedRight_isLocalDiffeomorph :
    IsLocalDiffeomorph cylinderModel coreModel ∞ taperedEndCollars.right := by
  let e : PartialDiffeomorph coreModel coreModel (ℂ × ℂ) OSpace ∞ :=
    ⟨seamSevenWeightedChart.symm.toPartialEquiv, seamSevenWeightedChart.open_target,
      seamSevenWeightedChart.open_source, seamSevenWeightedChart_smooth.2,
      seamSevenWeightedChart_smooth.1⟩
  intro p
  exact ((taperedProductDiffeomorph.isLocalDiffeomorph p).comp (hg :=
    TauCeti.isLocalDiffeomorph_subtype_val (U := TaperedBlock) _)).comp (hg :=
    e.isLocalDiffeomorphAt _ _ _ (taperedBlock_subset (taperedProduct p)))

private def negReal : ℝ ≃ₘ⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ where
  toEquiv := (Homeomorph.neg ℝ).toEquiv
  contMDiff_toFun := contMDiff_id.neg
  contMDiff_invFun := contMDiff_id.neg

private theorem heightLift_local (f : Band → Height)
    (hf : IsLocalDiffeomorph 𝓘(ℝ) 𝓘(ℝ) ∞ (fun r ↦ (f r : ℝ))) :
    IsLocalDiffeomorph 𝓘(ℝ) 𝓘(ℝ) ∞ f := by
  intro r
  let e := PartialDiffeomorph.subtypeVal 𝓘(ℝ) ∞ heightOpen ⟨f r⟩
  have he := e.symm.isLocalDiffeomorphAt _ _ _ (show (f r : ℝ) ∈ e.target by
    change (f r : ℝ) ∈ (PartialDiffeomorph.subtypeVal _ _ _ _).target
    rw [PartialDiffeomorph.subtypeVal_target]
    exact (f r).property)
  exact ((hf r).comp (hg := he)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ (PartialDiffeomorph.subtypeVal_symm_apply_coe
      (I := 𝓘(ℝ)) (n := ∞) heightOpen ⟨f r⟩ (f s)).symm)

private theorem leftEnd_local : IsLocalDiffeomorph cylinderModel cylinderModel ∞ leftEnd := by
  apply (Diffeomorph.refl ((𝓘(ℝ, ℂ)).prod (𝓡 1)) Section ∞).isLocalDiffeomorph.prodMap
  apply heightLift_local
  intro r
  exact (TauCeti.isLocalDiffeomorph_subtype_val (U := bandOpens) r).comp (hg :=
    negReal.isLocalDiffeomorph _)

private theorem rightEnd_local : IsLocalDiffeomorph cylinderModel cylinderModel ∞ rightEnd := by
  apply (Diffeomorph.refl ((𝓘(ℝ, ℂ)).prod (𝓡 1)) Section ∞).isLocalDiffeomorph.prodMap
  exact heightLift_local _ (TauCeti.isLocalDiffeomorph_subtype_val (U := bandOpens))

/-- Both directions of the tapered attaching map are smooth on their full domains. -/
theorem taperedAttachment_smooth :
    ContMDiffOn coreModel cylinderModel ∞ (attachment taperedEndCollars)
      (attachment taperedEndCollars).source ∧
    ContMDiffOn cylinderModel coreModel ∞ (attachment taperedEndCollars).symm
      (attachment taperedEndCollars).target := by
  let L := taperedEndCollars
  let e := attachment L
  have hs (p : Section × Band) : L.left p ∈ e.source ∧ L.right p ∈ e.source := by
    constructor
    · exact (show (L.left p, leftEnd p) ∈ OpenGlue.graph e by
        rw [attachment_graph]; exact Or.inl ⟨p, rfl⟩).1
    · exact (show (L.right p, rightEnd p) ∈ OpenGlue.graph e by
        rw [attachment_graph]; exact Or.inr ⟨p, rfl⟩).1
  constructor
  · intro x hx
    have hg : (x, e x) ∈ OpenGlue.graph e := ⟨hx, rfl⟩
    rw [attachment_graph] at hg
    rcases hg with ⟨p, hp⟩ | ⟨p, hp⟩
    · rw [← (show L.left p = x from congrArg Prod.fst hp)]
      have h : IsLocalDiffeomorphAt cylinderModel cylinderModel ∞ (e ∘ L.left) p := by
        simpa only [show e ∘ L.left = leftEnd from funext (attachment_left L)] using leftEnd_local p
      exact (h.of_comp_right (taperedLeft_isLocalDiffeomorph p)).contMDiffAt.contMDiffWithinAt
    · rw [← (show L.right p = x from congrArg Prod.fst hp)]
      have h : IsLocalDiffeomorphAt cylinderModel cylinderModel ∞ (e ∘ L.right) p := by
        simpa only [show e ∘ L.right = rightEnd from funext (attachment_right L)] using rightEnd_local p
      exact (h.of_comp_right (taperedRight_isLocalDiffeomorph p)).contMDiffAt.contMDiffWithinAt
  · intro y hy
    have hg : (e.symm y, y) ∈ OpenGlue.graph e := ⟨e.map_target hy, e.right_inv hy⟩
    rw [attachment_graph] at hg
    rcases hg with ⟨p, hp⟩ | ⟨p, hp⟩
    · rw [← (show leftEnd p = y from congrArg Prod.snd hp)]
      have he : e.symm ∘ leftEnd = L.left := by
        funext q
        rw [Function.comp_apply, ← attachment_left L, e.left_inv (hs q).1]
      have h : IsLocalDiffeomorphAt cylinderModel coreModel ∞ (e.symm ∘ leftEnd) p :=
        he ▸ taperedLeft_isLocalDiffeomorph p
      exact (h.of_comp_right (leftEnd_local p)).contMDiffAt.contMDiffWithinAt
    · rw [← (show rightEnd p = y from congrArg Prod.snd hp)]
      have he : e.symm ∘ rightEnd = L.right := by
        funext q
        rw [Function.comp_apply, ← attachment_right L, e.left_inv (hs q).2]
      have h : IsLocalDiffeomorphAt cylinderModel coreModel ∞ (e.symm ∘ rightEnd) p :=
        he ▸ taperedRight_isLocalDiffeomorph p
      exact (h.of_comp_right (rightEnd_local p)).contMDiffAt.contMDiffWithinAt

private abbrev Native := (ℂ × EuclideanSpace ℝ (Fin 1)) × ℝ

private def linearModel : Native ≃L[ℝ] BarFourModel.Four :=
  ContinuousLinearEquiv.ofFinrankEq (by simp [Native, BarFourModel.Four, Module.finrank_prod])

private def cylinderModelDiffeomorph :
    ModelProd (ModelProd ℂ (EuclideanSpace ℝ (Fin 1))) ℝ
      ≃ₘ⟮cylinderModel, 𝓡 4⟯ BarFourModel.Four where
  toEquiv := linearModel.toEquiv
  contMDiff_toFun := by
    simp only [cylinderModel, ← modelWithCornersSelf_prod]
    exact linearModel.contDiff.contMDiff
  contMDiff_invFun := by
    simp only [cylinderModel, ← modelWithCornersSelf_prod]
    exact linearModel.symm.contDiff.contMDiff

/-- The cable cylinder's product atlas in the common four-dimensional model. -/
@[instance_reducible] def cylinderChartedSpace : ChartedSpace BarFourModel.Four Cylinder :=
  cylinderModelDiffeomorph.toHomeomorph.chartedSpaceComp Cylinder

/-- The common-model cylinder atlas is smooth throughout the interval. -/
theorem cylinderIsManifold :
    letI := cylinderChartedSpace
    IsManifold (𝓡 4) ∞ Cylinder :=
  cylinderModelDiffeomorph.isManifold_chartedSpaceComp Cylinder

/-- The identity on cylinder points in the common and product atlases. -/
def cylinderBridge :
    letI := cylinderChartedSpace
    Cylinder ≃ₘ⟮𝓡 4, cylinderModel⟯ Cylinder :=
  cylinderModelDiffeomorph.chartedSpaceCompDiffeomorph Cylinder

/-- The tapered attachment has smooth transitions in the common real four-space. -/
theorem taperedAttachment_four_smooth :
    letI := BarFourModel.coreChartedSpace
    letI := cylinderChartedSpace
    ContMDiffOn (𝓡 4) (𝓡 4) ∞ (attachment taperedEndCollars)
      (attachment taperedEndCollars).source ∧
    ContMDiffOn (𝓡 4) (𝓡 4) ∞ (attachment taperedEndCollars).symm
      (attachment taperedEndCollars).target :=
  letI := BarFourModel.coreChartedSpace
  letI := cylinderChartedSpace
  ⟨cylinderBridge.symm.contMDiff.comp_contMDiffOn
      (taperedAttachment_smooth.1.comp BarFourModel.coreBridge.contMDiff.contMDiffOn (fun _ hx ↦ hx)),
    BarFourModel.coreBridge.symm.contMDiff.comp_contMDiffOn
      (taperedAttachment_smooth.2.comp cylinderBridge.contMDiff.contMDiffOn (fun _ hx ↦ hx))⟩

end

end ExoticS4.KnotBar.CableBar
