import ExoticS4.Paper.Manifold.OpenGlue

/-!
# Closed relations across an open gluing

A relation carried by one piece is closed in the glued space exactly when its
restrictions to both pieces are closed. On the other piece the restriction is
the original relation transported through the overlap (X l.618–623, 692–715).
-/

set_option autoImplicit false

open Set Topology

namespace ExoticS4.OpenGlue

universe u v

variable {M N : Type u} {P : Type v}
  [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]

/-- Pull a relation on the left piece across the overlap to the right piece. -/
def relationOnRight (e : OpenPartialHomeomorph M N) (R : Set (M × P)) : Set (N × P) :=
  {p | ∃ x ∈ e.source, (x, p.2) ∈ R ∧ e x = p.1}

/-- Closedness of a relation carried into the gluing by the left inclusion is equivalent
to closedness of the original relation and of its transport to the other piece. -/
theorem isClosed_image_inl_prod_iff (e : OpenPartialHomeomorph M N) (R : Set (M × P)) :
    IsClosed (Prod.map (inl e) (id : P → P) '' R) ↔
      IsClosed R ∧ IsClosed (relationOnRight e R) := by
  let f := Prod.map (inl e) (id : P → P)
  let g := Prod.map (inr e) (id : P → P)
  have hf : IsOpenEmbedding f := isOpenEmbedding_inl.prodMap IsOpenEmbedding.id
  have hg : IsOpenEmbedding g := isOpenEmbedding_inr.prodMap IsOpenEmbedding.id
  have hleft : f ⁻¹' (f '' R) = R := preimage_image_eq _ hf.injective
  have hright : g ⁻¹' (f '' R) = relationOnRight e R := by
    ext ⟨y, p⟩
    constructor
    · rintro ⟨⟨x, q⟩, hR, heq⟩
      have hq : q = p := congrArg Prod.snd heq
      have hxy : inl e x = inr e y := congrArg Prod.fst heq
      exact ⟨x, (inl_eq_inr_iff.mp hxy).1, hq ▸ hR, (inl_eq_inr_iff.mp hxy).2⟩
    · rintro ⟨x, hx, hR, hxy⟩
      exact ⟨(x, p), hR, Prod.ext (inl_eq_inr_iff.mpr ⟨hx, hxy⟩) rfl⟩
  constructor
  · intro h
    exact ⟨hleft ▸ h.preimage hf.continuous, hright ▸ h.preimage hg.continuous⟩
  · rintro ⟨hl, hr⟩
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    rintro ⟨z, p⟩ hz
    obtain ⟨x | y, rfl⟩ := mk_surjective (e := e) z
    · have hmem : (x, p) ∈ Rᶜ := fun h ↦ hz (mem_image_of_mem f h)
      have hopen : IsOpen (f '' Rᶜ) := hf.isOpenMap _ hl.isOpen_compl
      refine Filter.mem_of_superset (hopen.mem_nhds ⟨(x, p), hmem, rfl⟩) ?_
      rintro _ ⟨q, hq, rfl⟩ hbad
      exact hq (hleft ▸ (show q ∈ f ⁻¹' (f '' R) from hbad))
    · have hmem : (y, p) ∈ (relationOnRight e R)ᶜ :=
        fun h ↦ hz (show (y, p) ∈ g ⁻¹' (f '' R) from hright.symm ▸ h)
      have hopen : IsOpen (g '' (relationOnRight e R)ᶜ) := hg.isOpenMap _ hr.isOpen_compl
      refine Filter.mem_of_superset (hopen.mem_nhds ⟨(y, p), hmem, rfl⟩) ?_
      rintro _ ⟨q, hq, rfl⟩ hbad
      exact hq (hright ▸ (show q ∈ g ⁻¹' (f '' R) from hbad))

/-- A closed relation transported through an overlap is closed on the other piece
exactly when no point of its closure leaves the overlap. -/
theorem isClosed_relationOnRight_iff (e : OpenPartialHomeomorph M N)
    {R : Set (M × P)} (hR : IsClosed R) :
    IsClosed (relationOnRight e R) ↔ closure (relationOnRight e R) ⊆ Prod.fst ⁻¹' e.target := by
  constructor
  · intro h
    rw [h.closure_eq]
    rintro ⟨y, p⟩ ⟨x, hx, _, rfl⟩
    exact e.map_source hx
  · intro h
    apply isClosed_of_closure_subset
    rintro ⟨y, p⟩ hp
    have hy : y ∈ e.target := h hp
    let F := Prod.map e.symm (id : P → P)
    have hF : ContinuousAt F (y, p) :=
      ((e.continuousOn_symm.continuousAt (e.open_target.mem_nhds hy)).comp
        continuous_fst.continuousAt).prodMk continuous_snd.continuousAt
    have hsub : F '' relationOnRight e R ⊆ R := by
      rintro _ ⟨⟨z, q⟩, ⟨x, hx, hR', rfl⟩, rfl⟩
      change (e.symm (e x), q) ∈ R
      rwa [e.left_inv hx]
    have hmem : (e.symm y, p) ∈ R :=
      hR.closure_subset (closure_mono hsub (mem_closure_image hF hp))
    exact ⟨e.symm y, e.map_target hy, hmem, e.right_inv hy⟩

/-- If the gluing is Hausdorff, the partial homeomorphism's graph is closed. -/
theorem isClosed_graph_of_t2Space (e : OpenPartialHomeomorph M N) [T2Space (OpenGlue e)] :
    IsClosed (graph e) := by
  have h : graph e = {p : M × N | inl e p.1 = inr e p.2} := by
    ext p
    exact inl_eq_inr_iff.symm
  rw [h]
  exact isClosed_eq (continuous_inl.comp continuous_fst) (continuous_inr.comp continuous_snd)

/-- For a second attachment whose graph is carried by the original piece, Hausdorffness
of the final gluing is equivalent to closedness of the graph on that piece and on the
first attached piece. The first attachment is assumed to have closed graph. -/
theorem t2Space_iterated_iff {Q : Type u} [TopologicalSpace Q] [T2Space M] [T2Space N]
    [T2Space Q] (e : OpenPartialHomeomorph M N) (e' : OpenPartialHomeomorph (OpenGlue e) Q)
    (he : IsClosed (graph e)) (R : Set (M × Q))
    (hgraph : graph e' = Prod.map (inl e) (id : Q → Q) '' R) :
    T2Space (OpenGlue e') ↔ IsClosed R ∧ IsClosed (relationOnRight e R) := by
  let _ : T2Space (OpenGlue e) := t2Space he
  rw [← isClosed_image_inl_prod_iff e R, ← hgraph]
  constructor
  · intro ht
    let _ : T2Space (OpenGlue e') := ht
    exact isClosed_graph_of_t2Space e'
  · exact t2Space

end ExoticS4.OpenGlue
