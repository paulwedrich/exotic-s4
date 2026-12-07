import ExoticS4.Paper.Manifold.FourBarBasedCovers
import ExoticS4.Paper.Manifold.FourBarVertexCollapse
import ExoticS4.Paper.Manifold.OpenGlueNativeQuotient
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The free fundamental group of the sequential four-bar gluing

The based overlaps always factor through O. The vertex-collapse facts
therefore allow the four stable letters to be added in order. The labels here
record these based loops before their comparison with the polygon meridians
(X l.816–855).
-/

set_option autoImplicit false

noncomputable section

open Set Topology
open OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen

namespace ExoticS4.KnotBar.FourBarAttachment

open BarAttachment ProductBar

/-- The geometric loop maps agree in the two traversal-order presentations. -/
theorem mapLoops_eq_pathGroupMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (x : X) : mapLoops f x = PathGroup.map f x := by
  apply MonoidHom.ext
  intro z
  obtain ⟨p, rfl⟩ := pathClass_surjective x z
  rw [PathGroup.map_pathClass]
  apply toPathClass_injective (f x)
  simp [mapLoops, toPathClass, pathClass]
  rfl

/-- Continuous composition induces composition of the native loop maps. -/
theorem mapLoops_comp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X, Y)) (g : C(Y, Z)) (x : X) :
    mapLoops (g.comp f) x = (mapLoops g (f x)).comp (mapLoops f x) := by
  simp only [mapLoops_eq_pathGroupMap, PathGroup.map_comp]

private theorem mapBasedLoops_eq_one_of_mapLoops_eq_one
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {x : X} {y : Y} (k : Arrow y (f x)) (h : mapLoops f x = 1) :
    mapBasedLoops f k = 1 := by
  apply MonoidHom.ext
  intro z
  apply toPathClass_injective y
  have hz := congrArg (toPathClass (x := f x)) (DFunLike.congr_fun h z)
  simp [mapLoops] at hz
  simp [hz]

/-- If the right inclusion dies after a continuous map, so do its based conjugates. -/
theorem comp_rightLoops_eq_one
    {M N Y : Type} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace Y]
    {e : OpenPartialHomeomorph M N} {x : M} {y : N} (k : Arrow (OpenGlue.inl e x) (OpenGlue.inr e y))
    (f : C(OpenGlue e, Y))
    (h : PathGroup.map (f.comp ⟨OpenGlue.inr e, OpenGlue.continuous_inr⟩) y = 1) :
    (mapLoops f (OpenGlue.inl e x)).comp (OpenGlue.rightLoops e k) = 1 := by
  rw [OpenGlue.rightLoops, mapLoops_comp_based]
  exact mapBasedLoops_eq_one_of_mapLoops_eq_one _ _ ((mapLoops_eq_pathGroupMap _ _).trans h)

/-- The single new letter at a two-overlap attachment. -/
private abbrev AddedLetter := {j : Fin 2 // j ≠ 0}

namespace CoreBasedCover

variable {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
  {e : OpenPartialHomeomorph M N} {c : C(OSpace, M)}

/-- The induced inclusion of the common core after the attachment. -/
def nextCore (_C : CoreBasedCover e c) : C(OSpace, OpenGlue e) :=
  (⟨OpenGlue.inl e, OpenGlue.continuous_inl⟩ : C(M, OpenGlue e)).comp c

/-- Go out on overlap one and return along the preferred overlap zero. -/
def stableLetter (C : CoreBasedCover e c) : Loops (OpenGlue e) (C.nextCore oBase) :=
  C.starCover.stableLetter () 1

private theorem extendQuotient (C : CoreBasedCover e c) {α G : Type} [Group G]
    (q : Loops M (c oBase) →* FreeGroup α) (hq : Function.Surjective q)
    (hc : q.comp (mapLoops c oBase) = 1)
    (φ : Loops (OpenGlue e) (C.nextCore oBase) →* G)
    (hl : q.ker ≤ (φ.comp (OpenGlue.leftLoops e (c oBase))).ker)
    (hr : φ.comp (OpenGlue.rightLoops e (C.starCover.connectingPath () 0)) = 1) :
    ∃ F : Loops (OpenGlue e) (C.nextCore oBase) →* FreeGroup (α ⊕ AddedLetter),
      Function.Surjective F ∧ F.ker ≤ φ.ker ∧ F.comp (mapLoops (C.nextCore) oBase) = 1 ∧
        (∀ z, F (OpenGlue.leftLoops e (c oBase) z) = FreeGroup.map Sum.inl (q z)) ∧
        F C.stableLetter = FreeGroup.of (Sum.inr ⟨1, by decide⟩) := by
  let : PathConnectedSpace M := C.connectedLeft
  let : PathConnectedSpace N := C.connectedRight
  have he (i : Fin 2) (z : Loops (C.overlaps.regions i) ⟨c (C.point i), C.point_mem i⟩) :
      q (OpenGlue.regionLoops (C.overlaps.regions i) ⟨c (C.point i), C.point_mem i⟩
        ((C.corePath i).map c.continuous) z) = 1 := by
    change q (mapBasedLoops (ContinuousMap.subtypeVal (C.overlaps.regions i)) _ z) = 1
    exact (congrArg q (DFunLike.congr_fun (C.map_overlap_factors i) z).symm).trans
      (DFunLike.congr_fun hc _)
  obtain ⟨F, hF, hk, hOld, hNew⟩ := OpenGlue.exists_freeQuotient C.overlaps (c oBase) C.sidePoint
    (fun i ↦ ⟨c (C.point i), C.point_mem i⟩) 0 (fun i ↦ (C.corePath i).map c.continuous)
    C.rightPath q hq he
  refine ⟨F, hF, ?_, ?_, hOld, hNew 1 (by decide)⟩
  · exact hk.le.trans (OpenGlue.nativeVertexRelations_le_ker q (C.starCover.connectingPath () 0) φ hl hr)
  · apply MonoidHom.ext
    intro z
    change F (mapLoops ((⟨OpenGlue.inl e, OpenGlue.continuous_inl⟩ : C(M, OpenGlue e)).comp c) oBase z) = 1
    rw [mapLoops_comp]
    change F (OpenGlue.leftLoops e (c oBase) (mapLoops c oBase z)) = 1
    rw [hOld, show q (mapLoops c oBase z) = 1 from DFunLike.congr_fun hc z, map_one]

end CoreBasedCover


private def leftInclusion {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    (e : OpenPartialHomeomorph M N) : C(M, OpenGlue e) :=
  ⟨OpenGlue.inl e, OpenGlue.continuous_inl⟩

private def rightInclusion {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    (e : OpenPartialHomeomorph M N) : C(N, OpenGlue e) :=
  ⟨OpenGlue.inr e, OpenGlue.continuous_inr⟩

namespace CoreBasedCover

variable {M N Y : Type} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace Y]
  {e : OpenPartialHomeomorph M N} {c : C(OSpace, M)}

private def leftMap (_C : CoreBasedCover e c) : C(M, OpenGlue e) := leftInclusion e
private def rightMap (_C : CoreBasedCover e c) : C(N, OpenGlue e) := rightInclusion e
private def leftLoopMap (_C : CoreBasedCover e c) := OpenGlue.leftLoops e (c oBase)

private theorem extendAgainstMap (C : CoreBasedCover e c) {α : Type}
    (q : Loops M (c oBase) →* FreeGroup α) (hq : Function.Surjective q)
    (hc : q.comp (mapLoops c oBase) = 1)
    (f : C(OpenGlue e, Y))
    (hl : q.ker ≤ (mapLoops (f.comp C.leftMap) (c oBase)).ker)
    (hr : PathGroup.map (f.comp C.rightMap) C.sidePoint = 1) :
    ∃ F : Loops (OpenGlue e) (C.nextCore oBase) →* FreeGroup (α ⊕ AddedLetter),
      Function.Surjective F ∧ F.ker ≤ (mapLoops f (C.nextCore oBase)).ker ∧
        F.comp (mapLoops C.nextCore oBase) = 1 ∧
        (∀ z, F (C.leftLoopMap z) = FreeGroup.map Sum.inl (q z)) ∧
        F C.stableLetter = FreeGroup.of (Sum.inr ⟨1, by decide⟩) := by
  have he : (mapLoops f (C.nextCore oBase)).comp (OpenGlue.leftLoops e (c oBase)) =
      mapLoops (f.comp C.leftMap) (c oBase) := (mapLoops_comp C.leftMap f (c oBase)).symm
  exact C.extendQuotient q hq hc (mapLoops f (C.nextCore oBase))
    (by rw [he]; exact hl) (comp_rightLoops_eq_one _ f hr)

end CoreBasedCover

private def addedLetterIndex : AddedLetter ≃ Fin 1 where
  toFun := fun _ ↦ 0
  invFun := fun _ ↦ ⟨1, by decide⟩
  left_inv := fun j ↦ Subtype.ext (Fin.eq_one_of_ne_zero j.val j.property).symm
  right_inv := fun _ ↦ Subsingleton.elim _ _

private def appendIndex {α : Type} {n : ℕ} (e : α ≃ Fin n) : α ⊕ AddedLetter ≃ Fin (n + 1) :=
  (Equiv.sumCongr e addedLetterIndex).trans finSumFinEquiv

private def fourLetterIndex : ((((Fin 0 ⊕ AddedLetter) ⊕ AddedLetter) ⊕ AddedLetter) ⊕ AddedLetter) ≃ Fin 4 :=
  appendIndex (appendIndex (appendIndex (appendIndex (Equiv.refl (Fin 0)))))

variable (H₁₂ H₀₃ : KnotBarPiece) (a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ : Fin 2 → ℤ)
  (p : CableBar.Section × CableBar.Band)

local notation "Y" => Space H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
local notation "j" => coreMap H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃
local notation "C₁" => barTwelveBasedCover H₁₂ a₁₂ b₁₂
local notation "C₂" => barFortyFiveBasedCover H₁₂ a₁₂ b₁₂ a₄₅ b₄₅
local notation "C₃" => cableBasedCover H₁₂ a₁₂ b₁₂ a₄₅ b₄₅ p
local notation "C₄" => barZeroThreeBasedCover H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ p

/-- The actual based loops of the four attachments, in the order bar 12,
rounded bar 45, tapered cable, bar 03. All are based at the image of O's
basepoint in the four-bar gluing. -/
def basedStableLetters : Fin 4 → Loops Y (j oBase) :=
  ![(C₄).leftLoopMap ((C₃).leftLoopMap ((C₂).leftLoopMap (C₁).stableLetter)),
    (C₄).leftLoopMap ((C₃).leftLoopMap (C₂).stableLetter),
    (C₄).leftLoopMap (C₃).stableLetter, (C₄).stableLetter]

/-- The sequential four-bar space has free fundamental group on its four
actual based stable letters. The comparison with the polygon meridians uses
their separate geometric paths (X l.816–855). -/
theorem exists_mulEquiv_freeGroup
    (h₁₂ : a₁₂ 1 + b₁₂ 1 = 0) (h₄₅ : a₄₅ 1 + b₄₅ 1 = 1) (h₀₃ : a₀₃ 1 + b₀₃ 1 = 0) :
    ∃ E : Loops Y (j oBase) ≃* FreeGroup (Fin 4),
      ∀ i, E (basedStableLetters H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ p i) = FreeGroup.of i := by
  let f₄ : C(Y, Y) := ContinuousMap.id Y
  let f₃ : C(_, Y) := (C₄).leftMap
  let f₂ := f₃.comp (C₃).leftMap
  let f₁ := f₂.comp (C₂).leftMap
  let q₀ : Loops OSpace oBase →* FreeGroup (Fin 0) := 1
  have hq₀ : Function.Surjective q₀ := fun z ↦ ⟨1, Subsingleton.elim _ _⟩
  have hcore₀ : q₀.comp (mapLoops (ContinuousMap.id OSpace) oBase) = 1 := by
    apply MonoidHom.ext
    intro z
    exact Subsingleton.elim _ _
  have hmap₀ : mapLoops (f₁.comp (C₁).leftMap) oBase = 1 := by
    rw [mapLoops_eq_pathGroupMap]
    exact map_core_eq_one H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ h₁₂ h₄₅ h₀₃
  have hk₀ : q₀.ker ≤ (mapLoops (f₁.comp (C₁).leftMap) oBase).ker := by
    intro z hz
    rw [hmap₀]
    rfl
  have hside₁ : PathGroup.map (f₁.comp (C₁).rightMap) (C₁).sidePoint = 1 :=
    map_barTwelve_eq_one H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ h₁₂ h₄₅ h₀₃ _
  obtain ⟨F₁, hF₁, hk₁, hc₁, _, hn₁⟩ := (C₁).extendAgainstMap q₀ hq₀ hcore₀ f₁ hk₀ hside₁
  have hside₂ : PathGroup.map (f₂.comp (C₂).rightMap) (C₂).sidePoint = 1 :=
    map_barFortyFive_eq_one H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ h₁₂ h₄₅ h₀₃ _
  obtain ⟨F₂, hF₂, hk₂, hc₂, ho₂, hn₂⟩ := (C₂).extendAgainstMap F₁ hF₁ hc₁ f₂ hk₁ hside₂
  have hside₃ : PathGroup.map (f₃.comp (C₃).rightMap) (C₃).sidePoint = 1 :=
    map_cylinder_eq_one H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ h₁₂ h₄₅ h₀₃ _
  obtain ⟨F₃, hF₃, hk₃, hc₃, ho₃, hn₃⟩ := (C₃).extendAgainstMap F₂ hF₂ hc₂ f₃ hk₂ hside₃
  have hside₄ : PathGroup.map (f₄.comp (C₄).rightMap) (C₄).sidePoint = 1 :=
    map_finalBar_eq_one H₁₂ H₀₃ a₁₂ b₁₂ a₄₅ b₄₅ a₀₃ b₀₃ h₁₂ h₄₅ h₀₃ _
  obtain ⟨F₄, hF₄, hk₄, _, ho₄, hn₄⟩ := (C₄).extendAgainstMap F₃ hF₃ hc₃ f₄ hk₃ hside₄
  have hidentity : mapLoops f₄ ((C₄).nextCore oBase) = MonoidHom.id _ :=
    (mapLoops_eq_pathGroupMap _ _).trans (PathGroup.map_id _)
  have hinj : Function.Injective F₄ := by
    apply F₄.ker_eq_bot_iff.mp
    refine le_antisymm (fun z hz ↦ ?_) bot_le
    change z = 1
    exact (DFunLike.congr_fun hidentity z).symm.trans (hk₄ hz)
  let E := (MulEquiv.ofBijective F₄ ⟨hinj, hF₄⟩).trans (FreeGroup.freeGroupCongr fourLetterIndex)
  refine ⟨E, fun i ↦ ?_⟩
  fin_cases i
  · change FreeGroup.map fourLetterIndex (F₄ ((C₄).leftLoopMap
      ((C₃).leftLoopMap ((C₂).leftLoopMap (C₁).stableLetter)))) = _
    erw [ho₄, ho₃, ho₂, hn₁]
    simp only [FreeGroup.map.of]
    rfl
  · change FreeGroup.map fourLetterIndex (F₄ ((C₄).leftLoopMap ((C₃).leftLoopMap (C₂).stableLetter))) = _
    erw [ho₄, ho₃, hn₂]
    simp only [FreeGroup.map.of]
    rfl
  · change FreeGroup.map fourLetterIndex (F₄ ((C₄).leftLoopMap (C₃).stableLetter)) = _
    erw [ho₄, hn₃]
    simp only [FreeGroup.map.of]
    rfl
  · change FreeGroup.map fourLetterIndex (F₄ (C₄).stableLetter) = _
    rw [hn₄]
    simp only [FreeGroup.map.of]
    rfl

end ExoticS4.KnotBar.FourBarAttachment
