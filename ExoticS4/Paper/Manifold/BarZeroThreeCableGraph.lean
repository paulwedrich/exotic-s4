import ExoticS4.Paper.Manifold.CableSeamZeroLimit
import ExoticS4.Paper.Manifold.CableHandleAttachment
import ExoticS4.Paper.Manifold.OpenGlueClosedRelation

/-!
# The cable–03 overlap graph

The marked seam-three foot misses the cable. The two seam-zero branches approach neither
inner edge of its cylinder, so every limit of the mixed graph still lies in the cable
attaching target (X l.618–623, 692–715).
-/

open Set Topology

namespace ExoticS4.KnotBar

noncomputable section

open CableBar BarPantsCollar

local notation "E" => CableBar.attachment taperedEndCollars

/-- Closure on the cable side of the marked bar-03 relation stays inside the domain of the
inverse attaching map. No closed-ray condition on the knot bar is needed for this support bound. -/
theorem barZeroThreeCable_projection_closure :
    closure ((E) '' (barZeroThreeMarkedSeamPair.chart.target ∩ (E).source)) ⊆ (E).target := by
  let B := leftEnd '' {u : Section × Band | taperedEndCollars.left u ∈ range seamZeroBarCollar}
  let C := rightEnd '' {u : Section × Band | taperedEndCollars.right u ∈ range seamZeroBarCollar}
  have hsub : (E) '' (barZeroThreeMarkedSeamPair.chart.target ∩ (E).source) ⊆ B ∪ C := by
    rintro y ⟨x, ⟨hmark, hx⟩, hy⟩
    rw [BarAttachment.SeamPair.target_eq_range] at hmark
    have hzero : x ∈ range seamZeroBarCollar := by
      obtain ⟨p | p, hp⟩ := hmark
      · exact ⟨p, hp⟩
      · exact (disjoint_left.mp disjoint_seamThreeBarCollar_taperedCable ⟨_, hp⟩ hx).elim
    have hg : (x,y) ∈ OpenGlue.graph E := ⟨hx, hy⟩
    rw [attachment_graph] at hg
    rcases hg with ⟨u,hu⟩ | ⟨u,hu⟩
    · have h : taperedEndCollars.left u = x := congrArg Prod.fst hu
      exact Or.inl ⟨u, show taperedEndCollars.left u ∈ range seamZeroBarCollar from h.symm ▸ hzero, congrArg Prod.snd hu⟩
    · have h : taperedEndCollars.right u = x := congrArg Prod.fst hu
      exact Or.inr ⟨u, show taperedEndCollars.right u ∈ range seamZeroBarCollar from h.symm ▸ hzero, congrArg Prod.snd hu⟩
  intro y hz
  have hh : y ∈ closure (B ∪ C) := closure_mono hsub hz
  rw [closure_union] at hh
  rcases hh with hb | hc
  · have hy := seamZero_taperedLeft_closure_height hb
    let u : Section × Band := (y.1, ⟨-(y.2 : ℝ), by constructor <;> linarith [y.2.property.1]⟩)
    have he : leftEnd u = y := Prod.ext rfl (Subtype.ext (neg_neg _))
    have hg : (taperedEndCollars.left u, y) ∈ OpenGlue.graph E := by
      rw [attachment_graph]; exact Or.inl ⟨u, Prod.ext rfl he⟩
    exact (show (E) (taperedEndCollars.left u) = y from hg.2) ▸ (E).map_source hg.1
  · have hy := seamZero_taperedRight_closure_height hc
    let u : Section × Band := (y.1, ⟨(y.2 : ℝ), by constructor <;> linarith [y.2.property.2]⟩)
    have hg : (taperedEndCollars.right u, y) ∈ OpenGlue.graph E := by
      rw [attachment_graph]; exact Or.inr ⟨u, rfl⟩
    exact (show (E) (taperedEndCollars.right u) = y from hg.2) ▸ (E).map_source hg.1

/-- The cable-side marked bar-03 graph is closed for every certified bar with closed rays. -/
theorem barZeroThreeCable_isClosed (K : KnotBarPiece) (hK : K.space.IsClosedRays) (i j : Fin 2 → ℤ) :
    IsClosed (OpenGlue.relationOnRight E (OpenGlue.graph (BarAttachment.attachment barZeroThreeMarkedSeamPair K i j))) := by
  have : T2Space (BarAttachment.Space barZeroThreeMarkedSeamPair K i j) :=
    t2Space_of_closedTruncations _ barZeroThreeMarkedSeamPair_hasClosedTruncations K hK i j
  exact (OpenGlue.isClosed_relationOnRight_iff E (BarAttachment.isClosed_graph_of_t2Space _ K i j)).mpr
    (by
      intro p hp
      apply barZeroThreeCable_projection_closure
      refine closure_mono ?_ (mem_closure_image continuous_fst.continuousAt hp)
      rintro _ ⟨v, ⟨x,hx,hg,he⟩, rfl⟩
      exact ⟨x, ⟨BarAttachment.attachment_source barZeroThreeMarkedSeamPair K i j ▸ hg.1, hx⟩, he⟩)

namespace CableHandleAttachment

variable (H K : KnotBarPiece) (a b c d : Fin 2 → ℤ)
local notation "ι" => twoHandleCoreMap H K a b c d

/-- Transporting a core relation across the cable in the two-handle space gives the same
cylinder relation as transporting it before the handles were attached. -/
theorem relationOnRight_core_image {P : Type*} (L : EndCollars) (R : Set (OSpace × P)) :
    OpenGlue.relationOnRight (attachment H K a b c d L) (Prod.map ι (id : P → P) '' R) =
      OpenGlue.relationOnRight (CableBar.attachment L) R := by
  have hi : IsOpenEmbedding ι := (BarAttachment.isOpenEmbedding_core _ K c d).comp
    (BarAttachment.isOpenEmbedding_core _ H a b)
  have he (x : OSpace) : attachment H K a b c d L (ι x) = CableBar.attachment L x :=
    congrArg (CableBar.attachment L) (hi.toOpenPartialHomeomorph_left_inv (x := x))
  ext ⟨y,z⟩
  constructor
  · rintro ⟨x, hx, ⟨⟨u,v⟩, huv, hp⟩, hy⟩
    have hux : ι u = x := congrArg Prod.fst hp
    have hvz : v = z := congrArg Prod.snd hp
    subst x
    subst v
    rw [attachment_source] at hx
    obtain ⟨u',hu',hu⟩ := hx
    exact ⟨u, hi.injective hu ▸ hu', huv, (he u).symm.trans hy⟩
  · rintro ⟨u, hu, huz, hy⟩
    exact ⟨ι u, attachment_source H K a b c d L ▸ mem_image_of_mem _ hu, ⟨(u,z),huz,rfl⟩, (he u).trans hy⟩

/-- In the actual sequential attachment, the marked bar-03 graph restricted to the cable
piece is closed, independently of the interaction between the two preceding handle bars. -/
theorem barZeroThreeCable_isClosed (J : KnotBarPiece) (hJ : J.space.IsClosedRays) (i j : Fin 2 → ℤ) :
    IsClosed (OpenGlue.relationOnRight (attachment H K a b c d taperedEndCollars)
      (Prod.map ι (id : J.Bar → J.Bar) '' OpenGlue.graph (BarAttachment.attachment barZeroThreeMarkedSeamPair J i j))) := by
  rw [relationOnRight_core_image]
  exact KnotBar.barZeroThreeCable_isClosed J hJ i j

end CableHandleAttachment

end

end ExoticS4.KnotBar
