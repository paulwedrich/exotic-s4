import ExoticS4.Paper.Manifold.CableHandleAttachment
import ExoticS4.Paper.Manifold.CableTaperHausdorff
import ExoticS4.Paper.Manifold.OpenGlueClosedRelation

/-!
# Hausdorffness of the three-bar attachment from its mixed overlaps

A cable-side limit check on each stationary handle suffices for closedness
of the actual three-bar attaching graph. The handle collars may intersect
the cable collars (X l.618–623, 692–715).
-/

set_option autoImplicit false

open Set Topology

namespace ExoticS4.KnotBar.CableHandleAttachment

open BarAttachment CableBar

noncomputable section

private theorem isClosed_mixed {M N P : Type} [TopologicalSpace M] [TopologicalSpace N]
    [TopologicalSpace P] (e : OpenPartialHomeomorph M N) (f : OpenPartialHomeomorph M P)
    (he : IsClosed (OpenGlue.graph e))
    (hf : closure (f '' (e.source ∩ f.source)) ⊆ f.target) :
    IsClosed (OpenGlue.relationOnRight e (OpenGlue.graph f)) := by
  have h : IsClosed (OpenGlue.relationOnRight f (OpenGlue.graph e)) := by
    apply (OpenGlue.isClosed_relationOnRight_iff f he).2
    have hproj : Continuous (Prod.fst : P × N → P) := continuous_fst
    have hsub : Prod.fst '' OpenGlue.relationOnRight f (OpenGlue.graph e) ⊆
        f '' (e.source ∩ f.source) := by
      rintro _ ⟨⟨p, n⟩, ⟨x, hxf, ⟨hxe, _⟩, rfl⟩, rfl⟩
      exact ⟨x, ⟨hxe, hxf⟩, rfl⟩
    intro q hq
    exact hf (closure_mono hsub (mem_closure_image hproj.continuousAt hq))
  have hs : OpenGlue.relationOnRight e (OpenGlue.graph f) =
      Prod.swap ⁻¹' OpenGlue.relationOnRight f (OpenGlue.graph e) := by
    ext ⟨n, p⟩
    constructor
    · rintro ⟨x, hx, ⟨hx', hxp⟩, hxn⟩
      exact ⟨x, hx', ⟨hx, hxn⟩, hxp⟩
    · rintro ⟨x, hx, ⟨hx', hxn⟩, hxp⟩
      exact ⟨x, hx', ⟨hx, hxp⟩, hxn⟩
  rw [hs]
  exact h.preimage continuous_swap

variable (H K : KnotBarPiece) (a b c d : Fin 2 → ℤ)

local notation "A" => BarAttachment.attachment barTwelveSeamPair H a b
local notation "B" => BarAttachment.attachment
  (barFortyFiveSeamPair.liftToAttachment barTwelveSeamPair H a b) K c d
local notation "B₀" => BarAttachment.attachment barFortyFiveSeamPair K c d
local notation "ι" => twoHandleCoreMap H K a b c d
local notation "L" => CableBar.taperedEndCollars
local notation "F" => CableBar.attachment L

/-- The actual lifted cable graph is the image of its original graph under the two-handle
core inclusion. -/
theorem graph_eq_core_image (L' : CableBar.EndCollars) :
    OpenGlue.graph (attachment H K a b c d L') =
      Prod.map ι (id : CableBar.Cylinder → _) '' OpenGlue.graph (CableBar.attachment L') := by
  let e := attachment H K a b c d L'
  have he (x : OSpace) : e (ι x) = CableBar.attachment L' x := by
    have hi : IsOpenEmbedding ι := (BarAttachment.isOpenEmbedding_core _ K c d).comp
      (BarAttachment.isOpenEmbedding_core _ H a b)
    exact congrArg (CableBar.attachment L') (hi.toOpenPartialHomeomorph_left_inv (x := x))
  ext ⟨x, y⟩
  constructor
  · rintro ⟨hx, hxy⟩
    rw [attachment_source] at hx
    obtain ⟨u, hu, rfl⟩ := hx
    exact ⟨(u, y), ⟨hu, (he u).symm.trans hxy⟩, rfl⟩
  · rintro ⟨⟨u, v⟩, ⟨hu, huv⟩, heq⟩
    rw [← heq]
    exact ⟨attachment_source H K a b c d L' ▸ mem_image_of_mem _ hu, (he u).trans huv⟩

private theorem bar45_mixed {P : Type*} (R : Set (OSpace × P)) :
    OpenGlue.relationOnRight B (Prod.map (OpenGlue.inl A) (id : P → P) '' R) =
      OpenGlue.relationOnRight B₀ R := by
  have hs : (B).source = OpenGlue.inl A '' (B₀).source := by
    rw [BarAttachment.attachment_source, BarAttachment.attachment_source,
      SeamPair.target_eq_range, SeamPair.target_eq_range]
    change range (OpenGlue.inl A ∘ barFortyFiveSeamPair.chart) =
      OpenGlue.inl A '' range barFortyFiveSeamPair.chart
    exact range_comp _ _
  have hc (z : OSpace) (hz : z ∈ (B₀).source) : B (OpenGlue.inl A z) = B₀ z := by
    rw [BarAttachment.attachment_source, SeamPair.target_eq_range] at hz
    obtain ⟨p, rfl⟩ := hz
    change B ((barFortyFiveSeamPair.liftToAttachment barTwelveSeamPair H a b).chart p) =
      B₀ (barFortyFiveSeamPair.chart p)
    rw [BarAttachment.attachment_chart, BarAttachment.attachment_chart]
  ext ⟨y, p⟩
  constructor
  · rintro ⟨u, hu, hR, hy⟩
    rw [hs] at hu
    obtain ⟨x, hx, rfl⟩ := hu
    obtain ⟨⟨z, q⟩, hz, heq⟩ := hR
    have hzx : z = x := OpenGlue.inl_injective (congrArg Prod.fst heq)
    have hqp : q = p := congrArg Prod.snd heq
    exact ⟨x, hx, hzx ▸ hqp ▸ hz, (hc x hx).symm.trans hy⟩
  · rintro ⟨x, hx, hp, hy⟩
    exact ⟨OpenGlue.inl A x, hs.symm ▸ mem_image_of_mem _ hx,
      ⟨(x, p), hp, rfl⟩, (hc x hx).trans hy⟩

/-- A closed relation on the original core stays closed after the two handle
attachments if both transported relations on the handle pieces are closed. -/
theorem isClosed_core_image_prod {P : Type*} [TopologicalSpace P] (R : Set (OSpace × P))
    (hR : IsClosed R) (h12 : IsClosed (OpenGlue.relationOnRight A R))
    (h45 : IsClosed (OpenGlue.relationOnRight B₀ R)) :
    IsClosed (Prod.map ι (id : P → P) '' R) := by
  change IsClosed ((Prod.map (OpenGlue.inl B) (id : P → P) ∘
    Prod.map (OpenGlue.inl A) (id : P → P)) '' R)
  rw [image_comp, OpenGlue.isClosed_image_inl_prod_iff, bar45_mixed H K a b c d]
  exact ⟨(OpenGlue.isClosed_image_inl_prod_iff A _).2 ⟨hR, h12⟩, h45⟩

/-- The actual three-bar space is Hausdorff when its handle bars have closed
outward rays and the two cable-side overlap closures stay in the cable ends. -/
theorem tapered_t2Space (hH : H.space.IsClosedRays) (hK : K.space.IsClosedRays)
    (h12 : closure (F '' (barTwelveSeamPair.chart.target ∩ (F).source)) ⊆ (F).target)
    (h45 : closure (F '' (barFortyFiveSeamPair.chart.target ∩ (F).source)) ⊆ (F).target) :
    T2Space (Space H K a b c d L) := by
  let _ : T2Space (TwoHandleBarsSpace H K a b c d) := twoHandleBarsSpace_t2Space H K hH hK a b c d
  let _ : T2Space (OpenGlue A) := barTwelveSpace_t2Space H hH a b
  let _ : T2Space (OpenGlue B₀) := barFortyFiveSpace_t2Space K hK c d
  have hA := OpenGlue.isClosed_graph_of_t2Space A
  have hB := OpenGlue.isClosed_graph_of_t2Space B₀
  have hc12 : IsClosed (OpenGlue.relationOnRight A (OpenGlue.graph F)) := by
    apply isClosed_mixed A F hA
    simpa only [BarAttachment.attachment_source] using h12
  have hc45 : IsClosed (OpenGlue.relationOnRight B₀ (OpenGlue.graph F)) := by
    apply isClosed_mixed B₀ F hB
    simpa only [BarAttachment.attachment_source] using h45
  apply OpenGlue.t2Space
  rw [graph_eq_core_image]
  exact isClosed_core_image_prod H K a b c d _ taperedAttachment_graph_closed hc12 hc45

end

end ExoticS4.KnotBar.CableHandleAttachment
