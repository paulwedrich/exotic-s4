import ExoticS4.Paper.Manifold.CableSectionGroup
import ExoticS4.Paper.Manifold.OpenGlueStarCover

/-!
# The two overlap components of a bar attachment

A knot bar meets its receiving space in the two open pants collars. A cable
cylinder meets the core in its two parametrized end collars. These components
give the overlaps of the one-side van Kampen covers (X l.718–732, 816–855).
-/

set_option autoImplicit false

noncomputable section

open Set Topology
open OAI.AlgebraicTopology.VanKampen

namespace ExoticS4.KnotBar

universe u

private def twoCollarComponents {X Y : Type u} {P : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace P] [PathConnectedSpace P] (e : OpenPartialHomeomorph X Y)
    (f : Fin 2 → C(P, X)) (hf : ∀ i, IsOpenEmbedding (f i))
    (hsource : range (f 0) ∪ range (f 1) = e.source) (hd : Disjoint (range (f 0)) (range (f 1))) :
    OpenGlue.OverlapComponents e (Fin 2) where
  regions i := range (f i)
  union_eq_source := by
    rw [← hsource]
    ext x
    simp only [mem_iUnion, mem_union]
    constructor
    · rintro ⟨i, hi⟩
      fin_cases i
      · exact Or.inl hi
      · exact Or.inr hi
    · rintro (h | h)
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
  disjoint := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hd
    · exact hd.symm
    · exact (hij rfl).elim
  isOpen i := (hf i).isOpen_range
  isPathConnected i := isPathConnected_range (f i).continuous

namespace BarAttachment

open BarPantsCollar

variable {M : Type} [TopologicalSpace M] (S : SeamPair M) (H : KnotBarPiece) (a b : Fin 2 → ℤ)

/-- The connected components of the attaching source are the two pants collar images. -/
def overlapComponents : OpenGlue.OverlapComponents (attachment S H a b) (Fin 2) := by
  apply twoCollarComponents _ (seamInCore S)
  · intro i
    fin_cases i
    · exact S.isOpenEmbedding.comp IsOpenEmbedding.inl
    · exact S.isOpenEmbedding.comp IsOpenEmbedding.inr
  · rw [attachment_source, S.target_eq_range]
    ext x
    constructor
    · rintro (⟨p, rfl⟩ | ⟨p, rfl⟩)
      · exact ⟨.inl p, rfl⟩
      · exact ⟨.inr p, rfl⟩
    · rintro ⟨(p | p), rfl⟩
      · exact .inl ⟨p, rfl⟩
      · exact .inr ⟨p, rfl⟩
  · apply Set.disjoint_range_iff.mpr
    intro p q eq
    exact Sum.inl_ne_inr (S.isOpenEmbedding.injective eq)

/-- Component `i` is exactly the image of the receiving seam chart `i`. -/
@[simp] theorem overlapComponents_regions (i : Fin 2) :
    (overlapComponents S H a b).regions i = range (seamInCore S i) := rfl

/-- The bar cover marked by collar parameters and by paths in the two original pieces.
The first pants is the preferred component. -/
def pantsStarCover [PathConnectedSpace M] (x : M) (y : H.Bar) (p : Fin 2 → Domain)
    (α : ∀ i, Path x (seamInCore S i (p i)))
    (β : ∀ i, Path y (collar H i (a i) (b i) (p i))) : StarCover Unit (Fin 2) (Space S H a b) := by
  let : PathConnectedSpace H.Bar := barPathConnected H
  exact OpenGlue.starCover (overlapComponents S H a b) x y
    (fun i ↦ ⟨_, mem_range_self (p i)⟩) 0 α (fun i ↦ (β i).cast rfl <| by
      change attachment S H a b (S.chart (seamSum i (p i))) = _
      rw [attachment_chart, paired_seamSum])

/-- The two connecting paths travel along the prescribed core paths and
return along the sheared pants paths in the bar. -/
theorem pantsStarCover_connectingPath [PathConnectedSpace M] (x : M) (y : H.Bar) (p : Fin 2 → Domain)
    (α : ∀ i, Path x (seamInCore S i (p i)))
    (β : ∀ i, Path y (collar H i (a i) (b i) (p i))) (i : Fin 2) :
    (pantsStarCover S H a b x y p α β).connectingPath () i =
      Path.Homotopic.Quotient.mk (((α i).map (coreMap S H a b).continuous).trans
        (((β i).map (barMap S H a b).continuous).cast rfl
          (barMap_collar_eq_seamMap S H a b i (p i)).symm).symm) := rfl

end BarAttachment

namespace CableBar

/-- The cable section is path connected across its exceptional and ordinary regions. -/
theorem section_pathConnected : PathConnectedSpace Section := by
  have hc : IsPathConnected (coneSide : Set Section) :=
    isPathConnected_iff_pathConnectedSpace.mpr coneSideEquiv.symm.pathConnectedSpace
  have hh : IsPathConnected (holeSide : Set Section) :=
    isPathConnected_iff_pathConnectedSpace.mpr holeSide_pathConnected
  let z : holeBase := ⟨(3 / 2 : ℂ), mem_holeBase_of_bounds
    (by norm_num [show (3 / 2 : ℂ) - 1 = 1 / 2 by norm_num, norm_div])
    (by norm_num) (by norm_num)⟩
  have hboth : ((coneSide : Set Section) ∩ holeSide).Nonempty :=
    ⟨holeInclusion (z, 1), holeInclusion_mem_coneSide z (by norm_num [z]) 1, holeInclusion_mem_holeSide z 1⟩
  apply pathConnectedSpace_iff_univ.mpr
  convert hc.union hh hboth using 1
  symm
  apply eq_univ_of_forall
  intro p
  have hd : sectionOrbit p.val ∈ Metric.ball (1 : ℂ) (3 / 2) := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact p.property.1
  by_cases hp : (sectionOrbit p.val).re < 2
  · exact Or.inl ⟨hd, hp⟩
  · exact Or.inr ⟨⟨hd, lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (le_of_not_gt hp)⟩, p.property.2⟩

variable (L : EndCollars)

/-- The B and C charts as a family indexed in the order of the cable ends. -/
def endInCore : Fin 2 → C(Section × Band, OSpace) :=
  ![⟨L.left, L.left_open.continuous⟩, ⟨L.right, L.right_open.continuous⟩]

/-- The two components of the actual cable attaching source, for any pair of end collars. -/
def overlapComponents : OpenGlue.OverlapComponents (attachment L) (Fin 2) := by
  let : PathConnectedSpace Section := section_pathConnected
  let : PathConnectedSpace Band := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Ioo (1 / 2 : ℝ) 2).isPathConnected ⟨1, by norm_num⟩)
  apply twoCollarComponents _ (endInCore L)
  · intro i
    fin_cases i
    · exact L.left_open
    · exact L.right_open
  · ext x
    constructor
    · rintro (⟨p, rfl⟩ | ⟨p, rfl⟩)
      · exact (endPairHomeomorph L (.inl p)).property
      · exact (endPairHomeomorph L (.inr p)).property
    · intro hx
      obtain ⟨(p | p), he⟩ := (endPairHomeomorph L).surjective ⟨x, hx⟩
      · exact .inl ⟨p, congrArg Subtype.val he⟩
      · exact .inr ⟨p, congrArg Subtype.val he⟩
  · exact L.disjoint

/-- The preferred overlap is the image of the B-end collar. -/
@[simp] theorem overlapComponents_regions_zero : (overlapComponents L).regions 0 = range L.left := rfl

/-- The nonpreferred overlap is the image of the C-end collar. -/
@[simp] theorem overlapComponents_regions_one : (overlapComponents L).regions 1 = range L.right := rfl

/-- The based cable cover uses the specified core approaches and crosses the cylinder
at fixed section coordinate to reach its positive end. -/
def cylinderStarCover (x : OSpace) (p : Section × Band)
    (α : ∀ i, Path x (endInCore L i p)) : StarCover Unit (Fin 2) (Space L) := by
  let : PathConnectedSpace Section := section_pathConnected
  let : PathConnectedSpace Height := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Ioo (-2 : ℝ) 2).isPathConnected ⟨0, by norm_num⟩)
  apply OpenGlue.starCover (overlapComponents L) x (leftEnd p) (fun i ↦ ⟨_, mem_range_self p⟩) 0 α
  intro i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · exact (Path.refl (leftEnd p)).cast rfl (attachment_left L p)
  · obtain rfl : j = 0 := Subsingleton.elim _ _
    exact (across p.1 (leftEnd p).2 (rightEnd p).2).cast rfl (attachment_right L p)

/-- The positive-end connecting path runs out in the core and returns through
the cylinder from positive to negative height at fixed section coordinate. -/
theorem cylinderStarCover_connectingPath_one (x : OSpace) (p : Section × Band)
    (α : ∀ i, Path x (endInCore L i p)) :
    (cylinderStarCover L x p α).connectingPath () 1 =
      Path.Homotopic.Quotient.mk (((α 1).map (coreMap L).continuous).trans
        (((across p.1 (leftEnd p).2 (rightEnd p).2).map (cylinderMap L).continuous).cast rfl
          (core_right_eq_cylinder L p)).symm) := rfl

end CableBar
end ExoticS4.KnotBar
