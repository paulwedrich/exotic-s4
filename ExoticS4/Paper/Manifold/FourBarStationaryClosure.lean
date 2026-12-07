import ExoticS4.Paper.Manifold.BarZeroThreeStationarySeparation
import ExoticS4.Paper.Manifold.FourBarHausdorff
import ExoticS4.Paper.Manifold.SeamZeroBarFortyFive
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Hausdorffness after the four actual attachments

The stationary bar-12 overlap with bar 03 stays in a compact part of the
core, and the stationary bar-45 overlap is empty. Closed individual
attaching graphs then give closed mixed graphs (X l.618–623, 692–715).
-/

set_option autoImplicit false

open Set Topology

namespace ExoticS4.KnotBar.FourBarAttachment

open BarPantsCollar BarAttachment ProductBar

noncomputable section

private theorem isClosed_mixed_of_compact {M N P : Type} [TopologicalSpace M]
    [TopologicalSpace N] [TopologicalSpace P] (e : OpenPartialHomeomorph M N)
    (f : OpenPartialHomeomorph M P) (he : IsClosed (OpenGlue.graph e))
    (hf : IsClosed (OpenGlue.graph f)) {S : Set M} (hS : IsCompact S)
    (hcover : e.source ∩ f.source ⊆ S) :
    IsClosed (OpenGlue.relationOnRight e (OpenGlue.graph f)) := by
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let E : (N × P) × S → M × N := fun q ↦ (q.2.val, q.1.1)
  let F : (N × P) × S → M × P := fun q ↦ (q.2.val, q.1.2)
  have hec : Continuous E := (continuous_subtypeVal.comp continuous_snd).prodMk
    (continuous_fst.comp continuous_fst)
  have hfc : Continuous F := (continuous_subtypeVal.comp continuous_snd).prodMk
    (continuous_snd.comp continuous_fst)
  let T := E ⁻¹' OpenGlue.graph e ∩ F ⁻¹' OpenGlue.graph f
  have hc : IsClosed T := (he.preimage hec).inter (hf.preimage hfc)
  have hEq : Prod.fst '' T = OpenGlue.relationOnRight e (OpenGlue.graph f) := by
    ext ⟨n,p⟩
    constructor
    · rintro ⟨⟨⟨n',p'⟩,x⟩, ⟨⟨hxe,hen⟩,hxf⟩, hh⟩
      change (n',p') = (n,p) at hh
      rw [← hh]
      exact ⟨x.val,hxe,hxf,hen⟩
    · rintro ⟨x,hxe,⟨hxf,hfp⟩,hen⟩
      exact ⟨((n,p),⟨x,hcover ⟨hxe,hxf⟩⟩), ⟨⟨hxe,hen⟩,⟨hxf,hfp⟩⟩, rfl⟩
  rw [← hEq]
  exact isClosedMap_fst_of_compactSpace _ hc

/-- All points shared by bar 12 and bar 03 lie in a compact part of the
original filled core. -/
theorem exists_isCompact_barTwelve_barZeroThree :
    ∃ S : Set OSpace, IsCompact S ∧
      barTwelveSeamPair.chart.target ∩ barZeroThreeMarkedSeamPair.chart.target ⊆ S := by
  obtain ⟨S,hS,hs⟩ := exists_isCompact_seamThree_seamOne
  obtain ⟨T,hT,ht⟩ := exists_isCompact_seamThree_seamTwo
  refine ⟨S ∪ T, hS.union hT, ?_⟩
  rintro x ⟨h12,h03⟩
  have h3 : x ∈ range seamThreeBarCollar := by
    rw [SeamPair.target_eq_range] at h03
    rcases h03 with ⟨p | p,hp⟩
    · exact (disjoint_left.mp disjoint_seamZero_barTwelve
        ⟨p,(barZeroThreeMarkedSeamPair_inl p).symm.trans hp⟩ h12).elim
    · rw [barZeroThreeMarkedSeamPair_inr] at hp
      exact ⟨_,hp⟩
  rw [SeamPair.target_eq_range] at h12
  rcases h12 with ⟨q | q,hq⟩
  · exact .inl (hs ⟨h3,⟨q,hq⟩⟩)
  · exact .inr (ht ⟨h3,⟨q,hq⟩⟩)

/-- The actual attaching images of bars 45 and 03 are disjoint. -/
theorem disjoint_barFortyFive_barZeroThree :
    Disjoint barFortyFiveSeamPair.chart.target barZeroThreeMarkedSeamPair.chart.target := by
  rw [Set.disjoint_left]
  intro x h45 h03
  rw [SeamPair.target_eq_range] at h03
  rcases h03 with ⟨p | p,hp⟩
  · exact disjoint_left.mp disjoint_seamZero_barFortyFive
      ⟨p,(barZeroThreeMarkedSeamPair_inl p).symm.trans hp⟩ h45
  · rw [barZeroThreeMarkedSeamPair_inr] at hp
    exact disjoint_left.mp disjoint_seamThree_barFortyFive ⟨_,hp⟩ h45

/-- The actual four-bar space is Hausdorff whenever the two knot bars'
outward rays are closed. -/
theorem t2Space_of_closedRays (H J : KnotBarPiece) (a b c d i j : Fin 2 → ℤ)
    (hH : H.space.IsClosedRays) (hJ : J.space.IsClosedRays) :
    T2Space (Space H J a b c d i j) := by
  let _ : T2Space (BarAttachment.Space barZeroThreeMarkedSeamPair J i j) :=
    t2Space_of_closedTruncations _ barZeroThreeMarkedSeamPair_hasClosedTruncations J hJ i j
  let _ := barTwelveSpace_t2Space H hH a b
  let _ := barFortyFiveSpace_t2Space roundedProductBarPiece
    (fun r _ ↦ roundedEnd_isClosed_ray r) c d
  have hj := BarAttachment.isClosed_graph_of_t2Space barZeroThreeMarkedSeamPair J i j
  obtain ⟨S,hs,hcover⟩ := exists_isCompact_barTwelve_barZeroThree
  apply t2Space_of_closed_handle_relations H J a b c d i j hH hJ
  · apply isClosed_mixed_of_compact _ _ (BarAttachment.isClosed_graph_of_t2Space _ H a b) hj hs
    simpa only [BarAttachment.attachment_source] using hcover
  · apply isClosed_mixed_of_compact _ _
      (BarAttachment.isClosed_graph_of_t2Space _ roundedProductBarPiece c d) hj isCompact_empty
    rw [BarAttachment.attachment_source, BarAttachment.attachment_source]
    exact Eq.subset (Set.disjoint_iff_inter_eq_empty.mp disjoint_barFortyFive_barZeroThree)

end

end ExoticS4.KnotBar.FourBarAttachment
