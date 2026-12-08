import ExoticS4.Paper.Manifold.SatelliteBarAtlas
import ExoticS4.Paper.Manifold.SatelliteBoundarySurface

/-!
# The intrinsic boundary of the compact satellite bar

The smooth boundary is the marked surface formed by the two end pants, their
inner walls and the complementary annulus on the surviving knot torus.
-/

open TauCeti Set Topology TopologicalSpace Manifold Function Metric
open scoped Manifold ContDiff unitInterval NNReal

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite
namespace BarAtlas

open AnnulusEndpoint

private theorem corner_zero (q : CornerSpace) : CornerModel.IsBoundaryPoint q ↔ q.2.val 0 = 0 := by
  rw [(cornerDiffeomorph.isLocalDiffeomorph q).isBoundaryPoint_iff (by simp),
    ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val]
  have h := TauCeti.ModelWithCorners.mem_boundary_euclideanHalfSpace_iff (n := 2)
    (e := OpenPartialHomeomorph.refl (EuclideanHalfSpace 3))
    (x := (cornerDiffeomorph q).val) (mem_univ _)
  exact h.trans (by rw [show ((OpenPartialHomeomorph.refl (EuclideanHalfSpace 3)) (cornerDiffeomorph q).val).val 0 =
      q.2.val 0 from EuclideanHalfSpace.collarDiffeomorph_apply_zero (k := ∞) 2 _])

private theorem cuff_boundary (p : ℕ) (hp : Odd p) (c u : Bool) (θ : Circle) :
    (𝓡∂ 3).IsBoundaryPoint (fromPants p hp (InnerCorner.cuff c θ,endpointHeight u)) := by
  obtain ⟨hs,he⟩ := InnerCorner.chart_cuff p hp c u θ
  rw [(inner_local p hp c u hs).isBoundaryPoint_iff (by simp),corner_zero]
  dsimp only
  rw [he]
  exact EuclideanHalfSpace.normalRay_coe_apply_of_nonneg (le_refl 0)

private theorem annulus_end_boundary (p : ℕ) (hp : Odd p) (u : Bool) (θ : Circle) :
    (𝓡∂ 3).IsBoundaryPoint (fromPants p hp (pantsAnnulus (θ,endpointHeight u))) := by
  have hs := (Set.ext_iff.mp (typedChart_endpoint_source p hp u) _).mpr (mem_chart_source p hp u θ)
  rw [(outer_local p hp (some u) hs).isBoundaryPoint_iff (by simp),corner_zero]
  change (smoothCornerCoordinates (chart p hp u _)).2.val 0 = 0
  rw [chart_endpoint]
  exact EuclideanHalfSpace.normalRay_coe_apply_of_nonneg (le_refl 0)

private theorem annulus_boundary_iff (p : ℕ) (hp : Odd p) (θ : Circle) (t : I) :
    (𝓡∂ 3).IsBoundaryPoint (fromPants p hp (pantsAnnulus (θ,t))) ↔ t = 0 ∨ t = 1 := by
  by_cases h0 : t = 0
  · subst t
    exact iff_of_true (annulus_end_boundary p hp false θ) (Or.inl rfl)
  by_cases h1 : t = 1
  · subst t
    exact iff_of_true (annulus_end_boundary p hp true θ) (Or.inr rfl)
  have ht : (t : ℝ) ∈ Ioo 0 1 :=
    ⟨lt_of_le_of_ne t.property.1 (fun h ↦ h0 (Subtype.ext h.symm)),lt_of_le_of_ne t.property.2 (fun h ↦ h1 (Subtype.ext h))⟩
  have hi := interiorChart_annulus p hp θ t ht
  have hs := (Set.ext_iff.mp (typedChart_middle_source p hp) _).mpr hi.1
  apply iff_of_false _ (not_or.mpr ⟨h0,h1⟩)
  rw [(outer_local p hp none hs).isBoundaryPoint_iff (by simp),corner_zero]
  change (EuclideanHalfSpace.normalRay (interiorChart p hp _).2.2).val 0 ≠ 0
  rw [hi.2,EuclideanHalfSpace.normalRay_coe_apply_of_nonneg t.property.1]
  exact ht.1.ne'

private theorem regular_boundary (p : ℕ) (hp : Odd p) (w : RegularPants.Bank) :
    (𝓡∂ 3).IsBoundaryPoint (RegularPants.toBar p hp w) ↔ (RegularPants.nativeHomeomorph w).val ∈ retainedFaces := by
  rw [← (pants_local p hp w).isBoundaryPoint_iff (by simp)]
  change w ∈ (𝓡∂ 3).boundary RegularPants.Bank ↔ _
  rw [RegularPants.mem_boundary_iff]
  let q := (RegularPants.nativeHomeomorph w).val
  change ‖(q.1 : ℂ)‖ = 1/4 ∨ ‖(q.1 : ℂ)-1‖ = 1/4 ∨ (q.2:ℝ) = 0 ∨ (q.2:ℝ) = 1 ↔
    q.2 = 0 ∨ q.2 = 1 ∨ ‖(q.1:ℂ)‖ = 1/4 ∨ ‖(q.1:ℂ)-1‖ = 1/4
  have h0 : (q.2:ℝ) = 0 ↔ q.2 = 0 := ⟨fun h ↦ Subtype.ext h,fun h ↦ congrArg Subtype.val h⟩
  have h1 : (q.2:ℝ) = 1 ↔ q.2 = 1 := ⟨fun h ↦ Subtype.ext h,fun h ↦ congrArg Subtype.val h⟩
  rw [h0,h1]
  tauto

open private ExoticS4.KnotBar.Satellite.MarkedSatellite.RegularPants.on_cuff
  from ExoticS4.Paper.Manifold.SatelliteRegularPants
open private ExoticS4.KnotBar.Satellite.MarkedSatellite.retained_outer
  from ExoticS4.Paper.Manifold.SatelliteBoundarySurface

private theorem singular_center {q : Pants × I} (hn : q ∉ RegularPants.nativeOpen)
    (hr : ‖(q.1 : ℂ)‖ < 2) :
    ∃ (c u : Bool) (θ : Circle), (InnerCorner.cuff c θ,endpointHeight u) = q := by
  have h := fun hfaces ↦ hn ((RegularPants.mem_nativeOpen_iff q).mpr ⟨hr,hfaces⟩)
  have hz : ∃ c : Bool, ‖(q.1:ℂ) - InnerCorner.holeCenter c‖ = 1/4 := by
    by_cases h0 : 1/4 < ‖(q.1:ℂ)‖
    · exact ⟨true,le_antisymm (le_of_not_gt (fun h1 ↦ h (Or.inl ⟨h0,h1⟩))) q.1.property.2.1⟩
    · exact ⟨false,by simpa [InnerCorner.holeCenter] using le_antisymm (le_of_not_gt h0) q.1.property.1⟩
  have ht : ∃ u : Bool, q.2 = endpointHeight u := by
    by_cases h0 : 0 < (q.2:ℝ)
    · exact ⟨true,Subtype.ext (le_antisymm q.2.property.2 (le_of_not_gt (fun h1 ↦ h (Or.inr ⟨h0,h1⟩))))⟩
    · exact ⟨false,Subtype.ext (le_antisymm (le_of_not_gt h0) q.2.property.1)⟩
  obtain ⟨c,hc⟩ := hz
  obtain ⟨u,hu⟩ := ht
  obtain ⟨θ,hθ⟩ := ExoticS4.KnotBar.Satellite.MarkedSatellite.RegularPants.on_cuff hc
  exact ⟨c,u,θ,Prod.ext hθ hu.symm⟩

/-- On the original pants product the intrinsic boundary is precisely its two
end faces and two inner walls. The open attaching annulus becomes interior. -/
theorem fromPants_boundary_iff (p : ℕ) (hp : Odd p) (q : Pants × I) :
    (𝓡∂ 3).IsBoundaryPoint (fromPants p hp q) ↔ q ∈ retainedFaces := by
  by_cases ho : q ∈ range pantsAnnulus
  · obtain ⟨⟨θ,t⟩,rfl⟩ := ho
    exact (annulus_boundary_iff p hp θ t).trans
      (ExoticS4.KnotBar.Satellite.MarkedSatellite.retained_outer (θ,t)).symm
  by_cases h : q ∈ RegularPants.nativeOpen
  · exact regular_boundary p hp (RegularPants.nativeHomeomorph.symm ⟨q,h⟩)
  have hr := lt_of_le_of_ne q.1.property.2.2 (fun he ↦ ho ((mem_outerWall q).mpr he))
  obtain ⟨c,u,θ,rfl⟩ := singular_center h hr
  apply iff_of_true (cuff_boundary p hp c u θ)
  cases u
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)

private theorem pants_marked (p : ℕ) (hp : Odd p) (q : Pants × I) :
    fromPants p hp q ∈ range (boundarySurface p hp) ↔ q ∈ retainedFaces := by
  rw [boundarySurface_range]
  refine ⟨?_,fun h ↦ Or.inl ⟨q,h,rfl⟩⟩
  rintro (⟨w,hw,he⟩ | ⟨a,ha⟩)
  · exact (fromPants_closed p hp).injective he ▸ hw
  obtain ⟨rfl,ht⟩ := (pants_eq_outsideAnnulus_iff p hp q a).mp ha.symm
  exact (ExoticS4.KnotBar.Satellite.MarkedSatellite.retained_outer a).mpr ht

private theorem exterior_marked (p : ℕ) (hp : Odd p) (x : ExteriorBank.away p hp) :
    ExteriorBank.includeBank p hp x ∈ range (boundarySurface p hp) ↔ x.val ∈ range (knotBoundary p hp) := by
  rw [boundarySurface_range,outsideAnnulus_range]
  constructor
  · rintro (⟨q,-,hq⟩ | ⟨v,-,hv⟩)
    · obtain ⟨a,-,ha⟩ := (bar_identify_iff p hp q x.val).mp hq
      exact (x.property ⟨a,ha⟩).elim
    · exact ⟨v,(fromExterior_closed p hp).injective hv⟩
  rintro ⟨v,hv⟩
  refine Or.inr ⟨v,?_,congrArg (fromExterior p hp) hv⟩
  rintro ⟨r,hr,he⟩
  let t : I := ⟨r+1/2,by constructor <;> linarith [hr.1,hr.2]⟩
  apply x.property
  refine ⟨(v.1,t),Eq.trans ?_ hv⟩
  apply congrArg (knotBoundary p hp)
  change (v.1,longitudeArc t) = v
  apply Prod.ext (by rfl)
  change Circle.exp (r+1/2-1/2) = v.2
  simpa using he

/-- The intrinsic smooth boundary of the actual compact satellite bar is the
previously embedded marked pants-product boundary surface. -/
theorem boundary_eq_boundarySurface (p : ℕ) (hp : Odd p) :
    (𝓡∂ 3).boundary (Bar p hp) = range (boundarySurface p hp) := by
  ext x
  by_cases h : x ∈ range (fromPants p hp)
  · obtain ⟨q,rfl⟩ := h
    exact (fromPants_boundary_iff p hp q).trans (pants_marked p hp q).symm
  have hc := TauCeti.TopCat.range_union_range_of_isPushout
    (CategoryTheory.IsPushout.of_hasPushout (TopCat.ofHom pantsAnnulus) (TopCat.ofHom (meridionalAnnulus p hp)))
  obtain ⟨w,rfl⟩ := (show x ∈ range (fromPants p hp) ∪ range (fromExterior p hp) from hc.symm ▸ mem_univ x).resolve_left h
  have hw : w ∈ ExteriorBank.away p hp := by
    rintro ⟨a,rfl⟩
    exact h ⟨_,(bar_identify_iff p hp _ _).mpr ⟨a,rfl,rfl⟩⟩
  let z : ExteriorBank.away p hp := ⟨w,hw⟩
  change (𝓡∂ 3).IsBoundaryPoint (ExteriorBank.includeBank p hp z) ↔ _
  rw [← (exterior_local p hp z).isBoundaryPoint_iff (by simp), ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val]
  change w ∈ (𝓡∂ 3).boundary (Exterior p hp) ↔ _
  rw [ExteriorAtlas.boundary_eq_knotBoundary]
  exact (exterior_marked p hp z).symm

/-- The original parametrization of the pants-product boundary as the entire
intrinsic boundary of the compact satellite bar. -/
def boundaryHomeomorph (p : ℕ) (hp : Odd p) :
    pantsProductBoundary ≃ₜ (𝓡∂ 3).boundary (Bar p hp) :=
  (boundarySurface_closed p hp).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (boundary_eq_boundarySurface p hp).symm)

@[simp] theorem boundaryHomeomorph_apply_coe (p : ℕ) (hp : Odd p) (q : pantsProductBoundary) :
    (boundaryHomeomorph p hp q).val = boundarySurface p hp q := rfl

end BarAtlas
end ExoticS4.KnotBar.Satellite.MarkedSatellite
