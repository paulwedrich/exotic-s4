import ExoticS4.Paper.Manifold.BarZeroThreeCableGraph
import ExoticS4.Paper.Manifold.FourBarAttachment
import ExoticS4.Paper.Manifold.ThreeBarOverlapClosure

/-!
# The four-bar attaching graph

The cable–03 mixed graph stays closed even though these attaching regions
meet. Thus Hausdorffness reduces to the two transported graphs between
bar 03 and the stationary handles (X l.618–623, 692–715).
-/

set_option autoImplicit false

open Set Topology

namespace ExoticS4.KnotBar.FourBarAttachment

open BarAttachment CableBar ProductBar

noncomputable section

variable (H J : KnotBarPiece) (a b c d i j : Fin 2 → ℤ)

local notation "E" => CableHandleAttachment.attachment H roundedProductBarPiece a b c d taperedEndCollars
local notation "ι₂" => twoHandleCoreMap H roundedProductBarPiece a b c d
local notation "ι₃" => CableHandleAttachment.coreMap H roundedProductBarPiece a b c d taperedEndCollars
local notation "R" => OpenGlue.graph (BarAttachment.attachment barZeroThreeMarkedSeamPair J i j)
local notation "A" => BarAttachment.attachment barTwelveSeamPair H a b
local notation "B" => BarAttachment.attachment barFortyFiveSeamPair roundedProductBarPiece c d

/-- The final bar-03 graph is the image of its original graph under inclusion
of the common core into the three-bar space. -/
theorem graph_eq_core_image :
    OpenGlue.graph (BarAttachment.attachment (seamPair H a b c d) J i j) =
      Prod.map ι₃ (id : J.Bar → J.Bar) '' R := by
  rw [BarAttachment.graph_eq_range, BarAttachment.graph_eq_range, ← range_comp]
  rfl

/-- Hausdorffness of the actual four-bar space reduces to closedness of the two
mixed graphs between bar 03 and the stationary handles. The cable contribution
uses its verified overlap bounds. -/
theorem t2Space_of_closed_handle_relations (hH : H.space.IsClosedRays) (hJ : J.space.IsClosedRays)
    (h12 : IsClosed (OpenGlue.relationOnRight A R))
    (h45 : IsClosed (OpenGlue.relationOnRight B R)) :
    T2Space (Space H J a b c d i j) := by
  let _ := CableHandleAttachment.tapered_t2Space_of_closedRays
    H roundedProductBarPiece a b c d hH (fun r _ ↦ roundedEnd_isClosed_ray r)
  let _ : T2Space (BarAttachment.Space barZeroThreeMarkedSeamPair J i j) :=
    t2Space_of_closedTruncations _ barZeroThreeMarkedSeamPair_hasClosedTruncations J hJ i j
  have hr : IsClosed R := BarAttachment.isClosed_graph_of_t2Space _ J i j
  have hm := CableHandleAttachment.isClosed_core_image_prod
    H roundedProductBarPiece a b c d R hr h12 h45
  apply OpenGlue.t2Space
  rw [graph_eq_core_image]
  change IsClosed ((Prod.map (OpenGlue.inl E) (id : J.Bar → J.Bar) ∘
    Prod.map ι₂ (id : J.Bar → J.Bar)) '' R)
  rw [image_comp, OpenGlue.isClosed_image_inl_prod_iff]
  exact ⟨hm, CableHandleAttachment.barZeroThreeCable_isClosed
    H roundedProductBarPiece a b c d J hJ i j⟩

end

end ExoticS4.KnotBar.FourBarAttachment
