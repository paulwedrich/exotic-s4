module

public import ExoticS4.Lib.Homological.DGCat.BarLength
public import ExoticS4.Lib.Homological.EvenEndNilpotence

/-!
# Bar-length descent for even, possibly shifted, end actions

`BarLength` proves that local nilpotence on internal layer cohomology descends
through the bar-length filtration (F l.2729–2756, 2779–2786), but only for
chain endomorphisms of bidegree zero. The end actions of F l.2770–2786 are
built from sweep symbols: they shift the bidegree and their sums mix several
bidegrees. `EvenEndNilpotence` packages such operators as the *even
operators* `evenEnds A`, the linear endomorphisms commuting with `d` and
`sgn`, acting on cohomology by `evenMapH`. This file runs the bar-length
descent for them.

* **Top components.** The layer projections and inclusions commute with the
  parity operator, so the top (length-preserving) component
  `barTopLinear f n` of an even, length-preserving operator is an even
  operator on the internal layer (`barTopLinear_mem_evenEnds`). The
  length-preserving operators form a subalgebra `barLengthEnds`, and taking the
  top component is a `k`-algebra homomorphism `barTopAlg` on even,
  length-preserving operators: the top component of a polynomial in sweep
  symbols is the same polynomial in their top components.
* **Descent.** If the top action on every internal layer is locally nilpotent
  on layer cohomology, the action on the total cohomology of the bar is
  locally nilpotent (`barEven_locallyNilpotent_of_layers`), and the same holds
  for the difference of two end actions
  (`even_end_difference_locallyNilpotent_of_layers`). If the top actions
  vanish, or the two top actions agree, the `(n + 1)`-th power kills every
  class of length at most `n` (`barEven_pow_kills`,
  `even_end_difference_pow_kills`).
* **Shifted actions.** A length-preserving linear map commuting with `d` and
  shifting the bidegree by `(2a, b)` satisfies these hypotheses
  (`shifted_end_difference_locallyNilpotent_of_layers`), and on chain
  endomorphisms of bidegree zero the top action is `barTopMap`
  (`evenMapH_barTopLinear_hom`), recovering the statements of `BarLength`.

The identification of the actual sweep end actions on the sewn bar, and of
their top components with string actions, remains open.
-/

@[expose] public section

namespace ExoticS4.DGCat

open GComplex

variable {k : Type} [CommRing k] {C : DGCat k}
variable (M : C.RightModule) (L : C.LeftModule)

/-! ### Parity and the layers -/

theorem barLayerProj_sgn (n : ℕ) (x : (barTensor M L).V) :
    barLayerProj M L n ((barTensor M L).sgn x) =
      (barLayer M L n).sgn (barLayerProj M L n x) := by
  have e : barLayerProj M L n ∘ₗ (barTensor M L).sgn =
      (barLayer M L n).sgn ∘ₗ barLayerProj M L n :=
    (barTensor M L).hom_ext fun h q y hy => by
      simp only [LinearMap.comp_apply]
      rw [(barTensor M L).sgn_deg h q y hy, map_zsmul,
        (barLayer M L n).sgn_deg h q _ (barLayerProj_mem M L n hy)]
  exact LinearMap.congr_fun e x

theorem barLayerIncl_sgn (n : ℕ) (x : (barLayer M L n).V) :
    barLayerIncl M L n ((barLayer M L n).sgn x) =
      (barTensor M L).sgn (barLayerIncl M L n x) := by
  have e : barLayerIncl M L n ∘ₗ (barLayer M L n).sgn =
      (barTensor M L).sgn ∘ₗ barLayerIncl M L n :=
    (barLayer M L n).hom_ext fun h q y hy => by
      simp only [LinearMap.comp_apply]
      rw [(barLayer M L n).sgn_deg h q y hy, map_zsmul,
        (barTensor M L).sgn_deg h q _ (barLayerIncl_mem M L n hy)]
  exact LinearMap.congr_fun e x

/-! ### Length-preserving operators and their top components -/

/-- The length-preserving linear endomorphisms of the bar form a subalgebra. -/
noncomputable def barLengthEnds : Subalgebra k (Module.End k (barTensor M L).V) where
  carrier := {f | PreservesLengthLinear M L f}
  mul_mem' {f g} hf hg n x hx := hf n (g x) (hg n x hx)
  add_mem' {f g} hf hg n x hx := add_mem (hf n x hx) (hg n x hx)
  algebraMap_mem' c n x hx := by
    rw [Module.algebraMap_end_apply]
    exact Submodule.smul_mem _ c hx

theorem mem_barLengthEnds {f : Module.End k (barTensor M L).V} :
    f ∈ barLengthEnds M L ↔ PreservesLengthLinear M L f :=
  Iff.rfl

theorem barTopLinear_one (n : ℕ) :
    barTopLinear M L (1 : Module.End k (barTensor M L).V) n = 1 :=
  LinearMap.ext fun x => barLayerProj_incl M L n x

theorem barTopLinear_add (f g : Module.End k (barTensor M L).V) (n : ℕ) :
    barTopLinear M L (f + g) n = barTopLinear M L f n + barTopLinear M L g n :=
  LinearMap.ext fun x => by
    simp only [barTopLinear, LinearMap.comp_apply, LinearMap.add_apply, map_add]

theorem barTopLinear_sub (f g : Module.End k (barTensor M L).V) (n : ℕ) :
    barTopLinear M L (f - g) n = barTopLinear M L f n - barTopLinear M L g n :=
  LinearMap.ext fun x => by
    simp only [barTopLinear, LinearMap.comp_apply, LinearMap.sub_apply, map_sub]

theorem barTopLinear_smul (c : k) (f : Module.End k (barTensor M L).V) (n : ℕ) :
    barTopLinear M L (c • f) n = c • barTopLinear M L f n :=
  LinearMap.ext fun x => by
    simp only [barTopLinear, LinearMap.comp_apply, LinearMap.smul_apply, map_smul]

/-- The top component of a composite of length-preserving operators is the
composite of the top components: the length-lowering corrections never return
to the top layer. -/
theorem barTopLinear_mul {f g : Module.End k (barTensor M L).V}
    (hf : PreservesLengthLinear M L f) (hg : PreservesLengthLinear M L g) (n : ℕ) :
    barTopLinear M L (f * g) n = barTopLinear M L f n * barTopLinear M L g n :=
  LinearMap.ext fun x =>
    barLayerProj_mapLinear M L f hf n (hg n _ (barLayerIncl_mem_length M L le_rfl x))

theorem barTopLinear_pow {f : Module.End k (barTensor M L).V}
    (hf : PreservesLengthLinear M L f) (n j : ℕ) :
    barTopLinear M L (f ^ j) n = barTopLinear M L f n ^ j := by
  induction j with
  | zero => simpa only [pow_zero] using barTopLinear_one M L n
  | succ j ih =>
    rw [pow_succ, barTopLinear_mul M L ((barLengthEnds M L).pow_mem hf j) hf n, ih, pow_succ]

/-- The top component of an even, length-preserving operator is an even operator
on the internal layer. -/
theorem barTopLinear_mem_evenEnds {f : Module.End k (barTensor M L).V}
    (hf : PreservesLengthLinear M L f) (he : f ∈ evenEnds (barTensor M L)) (n : ℕ) :
    barTopLinear M L f n ∈ evenEnds (barLayer M L n) :=
  mem_evenEnds (barTopLinear_d M L f hf (evenEnds_d he) n) fun x => by
    simp only [barTopLinear, LinearMap.comp_apply]
    rw [barLayerIncl_sgn, evenEnds_sgn he, barLayerProj_sgn]

/-- The even, length-preserving operators on the bar. -/
noncomputable def barEvenLengthEnds : Subalgebra k (Module.End k (barTensor M L).V) :=
  evenEnds (barTensor M L) ⊓ barLengthEnds M L

/-- Taking the top component on the layer of length `n` is a homomorphism of
`k`-algebras from even, length-preserving operators on the bar to even operators
on the layer. -/
noncomputable def barTopAlg (n : ℕ) : barEvenLengthEnds M L →ₐ[k] evenEnds (barLayer M L n) where
  toFun f := ⟨barTopLinear M L f.val n, barTopLinear_mem_evenEnds M L
    (Algebra.mem_inf.1 f.property).2 (Algebra.mem_inf.1 f.property).1 n⟩
  map_one' := Subtype.ext (barTopLinear_one M L n)
  map_mul' f g := Subtype.ext
    (barTopLinear_mul M L (Algebra.mem_inf.1 f.property).2 (Algebra.mem_inf.1 g.property).2 n)
  map_zero' := Subtype.ext (LinearMap.ext fun x => by
    simp only [barTopLinear, LinearMap.comp_apply, ZeroMemClass.coe_zero, LinearMap.zero_apply,
      map_zero])
  map_add' f g := Subtype.ext (barTopLinear_add M L f.val g.val n)
  commutes' c := Subtype.ext (LinearMap.ext fun x => by
    simp only [barTopLinear, LinearMap.comp_apply, Subalgebra.coe_algebraMap,
      Module.algebraMap_end_apply, map_smul, barLayerProj_incl])

theorem barTopAlg_apply (n : ℕ) (f : barEvenLengthEnds M L) :
    (barTopAlg M L n f : Module.End k (barLayer M L n).V) = barTopLinear M L f.val n :=
  rfl

/-- On chain endomorphisms of bidegree zero the action of the top component is
`barTopMap`, as used in `BarLength`. -/
theorem evenMapH_barTopLinear_hom (f : GComplex.Hom (barTensor M L) (barTensor M L))
    (hf : PreservesLength M L f) (n : ℕ) :
    evenMapH (barTopLinear M L f.f n) (barTopLinear_mem_evenEnds M L hf f.f_mem_evenEnds n) =
      (barTopMap M L f hf n).mapH :=
  rfl

/-! ### The descent -/

section Descent

variable {M L}
variable {f : Module.End k (barTensor M L).V} (hf : PreservesLengthLinear M L f)
  (he : f ∈ evenEnds (barTensor M L))
include hf he

theorem barTop_evenMapH_cls (n : ℕ) {x : (barTensor M L).V} (hx : x ∈ barLength M L n)
    (hz : (barTensor M L).d x = 0) :
    evenMapH (barTopLinear M L f n) (barTopLinear_mem_evenEnds M L hf he n)
      ((barLayer M L n).cls (barLayerProj M L n x) (barLayerProj_closed M L n hx hz)) =
    (barLayer M L n).cls (barLayerProj M L n (f x))
      (barLayerProj_closed M L n (hf n x hx) (evenEnds_map_closed he hz)) :=
  (evenMapH_cls _ _ _).trans
    ((barLayer M L n).cls_congr _ _ (barLayerProj_mapLinear M L f hf n hx).symm)

/-- The primitive-removal step for an even operator: if its top component acts
by zero on the cohomology of the layer, it lowers the induced filtration on
total cohomology (F l.2729–2756). -/
theorem barEvenLengthH_lower (n : ℕ)
    (htop : evenMapH (barTopLinear M L f n) (barTopLinear_mem_evenEnds M L hf he n) = 0)
    {ξ : (barTensor M L).H} (hξ : ξ ∈ barLengthH M L n) :
    evenMapH f he ξ ∈ barLengthBelowH M L n := by
  obtain ⟨⟨x, hz⟩, hx, rfl⟩ := hξ
  exact barClass_mem_below_of_top_zero M L n (hf n x hx) (evenEnds_map_closed he hz)
    ((barTop_evenMapH_cls hf he n hx hz).symm.trans (LinearMap.congr_fun htop _))

/-- Sharp bound for an even, length-preserving operator with zero top action on
every internal layer: its `(n + 1)`-th power kills every class of length at
most `n`. -/
theorem barEven_pow_kills
    (htop : ∀ n, evenMapH (barTopLinear M L f n) (barTopLinear_mem_evenEnds M L hf he n) = 0)
    (n : ℕ) (ξ : (barTensor M L).H) (hξ : ξ ∈ barLengthH M L n) :
    (evenMapH f he ^ (n + 1)) ξ = 0 :=
  (barLengthFiltration M L).pow_kills (evenMapH f he)
    (fun x hx => by
      simpa only [barLengthBelowH_zero, Submodule.mem_bot, barLengthFiltration] using
        barEvenLengthH_lower hf he 0 (htop 0) hx)
    (fun n x hx => by
      simpa only [barLengthBelowH_succ, barLengthFiltration] using
        barEvenLengthH_lower hf he (n + 1) (htop (n + 1)) hx)
    n ξ hξ

private theorem barEven_iterated_class (n j : ℕ) {x : (barTensor M L).V}
    (hx : x ∈ barLength M L n) (hz : (barTensor M L).d x = 0) :
    ∃ (y : (barTensor M L).V) (hy : y ∈ barLength M L n) (hw : (barTensor M L).d y = 0),
      (evenMapH f he ^ j) ((barTensor M L).cls x hz) = (barTensor M L).cls y hw ∧
      (evenMapH (barTopLinear M L f n) (barTopLinear_mem_evenEnds M L hf he n) ^ j)
          ((barLayer M L n).cls (barLayerProj M L n x) (barLayerProj_closed M L n hx hz)) =
        (barLayer M L n).cls (barLayerProj M L n y) (barLayerProj_closed M L n hy hw) := by
  induction j with
  | zero => exact ⟨x, hx, hz, by simp, by simp⟩
  | succ j ih =>
    obtain ⟨y, hy, hw, ht, hl⟩ := ih
    exact ⟨f y, hf n y hy, evenEnds_map_closed he hw,
      by rw [pow_succ', mul_apply_eq_comp, ht, evenMapH_cls],
      by rw [pow_succ', mul_apply_eq_comp, hl, barTop_evenMapH_cls hf he n hy hw]⟩

/-- If an even, length-preserving operator on the sewn bar is locally nilpotent
on the cohomology of each internal layer, it is locally nilpotent on total
cohomology. The operator may shift the bidegree by even homological amounts
and mix several bidegrees, as the sweep-symbol end actions do
(F l.2770–2786). -/
theorem barEven_locallyNilpotent_of_layers
    (hlayers : ∀ n (ξ : (barLayer M L n).H), ∃ j,
      (evenMapH (barTopLinear M L f n) (barTopLinear_mem_evenEnds M L hf he n) ^ j) ξ = 0) :
    ∀ ξ : (barTensor M L).H, ∃ j, (evenMapH f he ^ j) ξ = 0 := by
  have lowers (n : ℕ) (ξ : (barTensor M L).H) (hξ : ξ ∈ barLengthH M L n) :
      ∃ j, (evenMapH f he ^ j) ξ ∈ barLengthBelowH M L n := by
    obtain ⟨⟨x, hz⟩, hx, rfl⟩ := hξ
    obtain ⟨j, hj⟩ := hlayers n
      ((barLayer M L n).cls (barLayerProj M L n x) (barLayerProj_closed M L n hx hz))
    obtain ⟨y, hy, hw, ht, hl⟩ := barEven_iterated_class hf he n j hx hz
    exact ⟨j, ht.symm ▸ barClass_mem_below_of_top_zero M L n hy hw (hl.symm.trans hj)⟩
  suffices ∀ n (ξ : (barTensor M L).H), ξ ∈ barLengthH M L n →
      ∃ j, (evenMapH f he ^ j) ξ = 0 by
    intro ξ
    obtain ⟨n, hn⟩ := barLengthH_exhaustive M L ξ
    exact this n ξ hn
  intro n
  induction n with
  | zero =>
    intro ξ hξ
    obtain ⟨j, hj⟩ := lowers 0 ξ hξ
    exact ⟨j, by simpa only [barLengthBelowH_zero, Submodule.mem_bot] using hj⟩
  | succ n ih =>
    intro ξ hξ
    obtain ⟨j, hj⟩ := lowers (n + 1) ξ hξ
    rw [barLengthBelowH_succ] at hj
    obtain ⟨i, hi⟩ := ih _ hj
    exact ⟨i + j, by simpa only [pow_add, mul_apply_eq_comp] using hi⟩

end Descent

/-! ### Differences of end actions -/

theorem evenMapH_sub {A : GComplex k} {f g : Module.End k A.V} (hf : f ∈ evenEnds A)
    (hg : g ∈ evenEnds A) :
    evenMapH (f - g) ((evenEnds A).sub_mem hf hg) = evenMapH f hf - evenMapH g hg := by
  refine LinearMap.ext fun ξ => ?_
  obtain ⟨x, hx, rfl⟩ := exists_cls ξ
  exact (Submodule.mkQ (A.coboundaries.comap A.cocycles.subtype)).map_sub
    ⟨f x, evenEnds_map_closed hf hx⟩ ⟨g x, evenEnds_map_closed hg hx⟩

section Difference

variable {M L}
variable {left right : Module.End k (barTensor M L).V}
  (hl : PreservesLengthLinear M L left) (hr : PreservesLengthLinear M L right)
  (el : left ∈ evenEnds (barTensor M L)) (er : right ∈ evenEnds (barTensor M L))
include hl hr el er

theorem barTop_evenMapH_sub (n : ℕ) :
    evenMapH (barTopLinear M L (left - right) n) (barTopLinear_mem_evenEnds M L
        ((barLengthEnds M L).sub_mem hl hr) ((evenEnds _).sub_mem el er) n) =
      evenMapH (barTopLinear M L left n) (barTopLinear_mem_evenEnds M L hl el n) -
        evenMapH (barTopLinear M L right n) (barTopLinear_mem_evenEnds M L hr er n) :=
  (evenMapH_congr _ _ (barTopLinear_sub M L left right n)).trans (evenMapH_sub _ _)

/-- Closed-page end-action descent for even, possibly shifted, end actions: if
the difference of the two top actions is locally nilpotent on the cohomology of
every internal layer, the difference of the two end actions is locally
nilpotent on the cohomology of the sewn bar (F l.2770–2786). -/
theorem even_end_difference_locallyNilpotent_of_layers
    (htop : ∀ n (ξ : (barLayer M L n).H), ∃ j,
      ((evenMapH (barTopLinear M L left n) (barTopLinear_mem_evenEnds M L hl el n) -
        evenMapH (barTopLinear M L right n) (barTopLinear_mem_evenEnds M L hr er n)) ^ j) ξ = 0) :
    ∀ ξ : (barTensor M L).H, ∃ j, ((evenMapH left el - evenMapH right er) ^ j) ξ = 0 := by
  rw [← evenMapH_sub el er]
  exact barEven_locallyNilpotent_of_layers ((barLengthEnds M L).sub_mem hl hr)
    ((evenEnds _).sub_mem el er) fun n => by
      rw [barTop_evenMapH_sub hl hr el er n]
      exact htop n

/-- If the two top actions agree on the cohomology of every internal layer, the
`(n + 1)`-th power of the difference of the end actions kills every class of
length at most `n` (F l.2729–2756). -/
theorem even_end_difference_pow_kills
    (htop : ∀ n,
      evenMapH (barTopLinear M L left n) (barTopLinear_mem_evenEnds M L hl el n) =
        evenMapH (barTopLinear M L right n) (barTopLinear_mem_evenEnds M L hr er n))
    (n : ℕ) (ξ : (barTensor M L).H) (hξ : ξ ∈ barLengthH M L n) :
    ((evenMapH left el - evenMapH right er) ^ (n + 1)) ξ = 0 := by
  rw [← evenMapH_sub el er]
  exact barEven_pow_kills ((barLengthEnds M L).sub_mem hl hr) ((evenEnds _).sub_mem el er)
    (fun n => by rw [barTop_evenMapH_sub hl hr el er n, htop n, sub_self]) n ξ hξ

end Difference

/-! ### Shifted end actions -/

/-- The descent for two length-preserving end actions that commute with the
differential and shift the bidegree by `(2a, b)` and `(2a', b')`. -/
theorem shifted_end_difference_locallyNilpotent_of_layers
    {left right : Module.End k (barTensor M L).V}
    (hl : PreservesLengthLinear M L left) (hr : PreservesLengthLinear M L right)
    (a b a' b' : ℤ)
    (hdl : ∀ h q x, x ∈ (barTensor M L).deg h q → left x ∈ (barTensor M L).deg (h + 2 * a) (q + b))
    (hdr : ∀ h q x, x ∈ (barTensor M L).deg h q →
      right x ∈ (barTensor M L).deg (h + 2 * a') (q + b'))
    (hcl : ∀ x, left ((barTensor M L).d x) = (barTensor M L).d (left x))
    (hcr : ∀ x, right ((barTensor M L).d x) = (barTensor M L).d (right x))
    (htop : ∀ n (ξ : (barLayer M L n).H), ∃ j,
      ((evenMapH (barTopLinear M L left n)
          (barTopLinear_mem_evenEnds M L hl (mem_evenEnds_of_shift a b hdl hcl) n) -
        evenMapH (barTopLinear M L right n)
          (barTopLinear_mem_evenEnds M L hr (mem_evenEnds_of_shift a' b' hdr hcr) n)) ^ j) ξ = 0) :
    ∀ ξ : (barTensor M L).H, ∃ j, ((evenMapH left (mem_evenEnds_of_shift a b hdl hcl) -
      evenMapH right (mem_evenEnds_of_shift a' b' hdr hcr)) ^ j) ξ = 0 :=
  even_end_difference_locallyNilpotent_of_layers hl hr _ _ htop

end ExoticS4.DGCat
