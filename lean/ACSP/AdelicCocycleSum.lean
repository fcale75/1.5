import ACSP.AdelicGroups
import ACSP.RelationSplitting

/-! # Summing normalized local cocycles on a restricted product -/
namespace ACSP.Kernel
noncomputable section
open Filter Relations CircleExtension
variable {ι R : Type} [Group R] {L : LocalGroups ι}

abbrev measurableCocycles (G : Type) [Group G] [TopologicalSpace G] :=
  @localCocycles G _ (borel G)

/-- The sections giving the cocycles are homomorphisms on the prescribed
compact subgroups at almost all places. -/
structure LocalDouble (L : LocalGroups ι) where
  c : ∀ v, measurableCocycles (L.G v)
  two : ∀ v x y, (c v).val (x,y) + (c v).val (x,y) = 0
  integral : ∀ᶠ v in cofinite, ∀ x ∈ L.K v, ∀ y ∈ L.K v, (c v).val (x,y) = 0

variable (D : LocalDouble L)

def LocalDouble.term (x y : L.H) (v : ι) : Circle :=
  (D.c v).val ((L.factor v).proj x,(L.factor v).proj y)

theorem LocalDouble.support (x y : L.H) : Function.HasFiniteSupport (D.term x y) := by
  suffices h : ∀ᶠ v in cofinite, D.term x y v = 0 from eventually_cofinite.mp h
  filter_upwards [D.integral,x.eventually,y.eventually] with v h hx hy
  exact h _ hx _ hy

def LocalDouble.sum (p : L.H × L.H) : Circle := ∑ᶠ v, D.term p.1 p.2 v

theorem LocalDouble.sum_two (x y : L.H) : D.sum (x,y) + D.sum (x,y) = 0 := by
  change (∑ᶠ v, D.term x y v) + (∑ᶠ v, D.term x y v) = 0
  rw [← finsum_add_distrib (D.support x y) (D.support x y)]
  exact finsum_eq_zero_of_forall_eq_zero fun v => D.two v _ _

theorem LocalDouble.single (v : ι) (x y : L.G v) :
    D.sum ((L.factor v).incl x,(L.factor v).incl y) = (D.c v).val (x,y) := by
  unfold sum
  rw [finsum_eq_single _ v]
  · simp only [LocalDouble.term,(L.factor v).left]
  intro w ne
  simp only [LocalDouble.term,L.disjoint ne,(D.c w).property.2.1]

theorem LocalDouble.identity (x y z : L.H) :
    D.sum (x,y) + D.sum (x*y,z) = D.sum (y,z) + D.sum (x,y*z) := by
  unfold sum
  rw [← finsum_add_distrib (D.support x y) (D.support (x*y) z),
    ← finsum_add_distrib (D.support y z) (D.support x (y*z))]
  congr 1
  funext v
  simp only [LocalDouble.term,map_mul]
  exact (D.c v).property.2.2.2.1 _ _ _

variable [Countable ι]

theorem LocalDouble.measurable [MeasurableSpace L.H] [BorelSpace L.H] :
    Measurable D.sum := by
  have m (v : ι) : Measurable (fun p : L.H × L.H => D.term p.1 p.2 v) := by
    let _ : MeasurableSpace (L.G v) := borel (L.G v)
    have : BorelSpace (L.G v) := ⟨rfl⟩
    have proj := (L.projection v).measurable
    exact (D.c v).property.1.comp ((proj.comp measurable_fst).prodMk (proj.comp measurable_snd))
  have eq : D.sum = fun p : L.H × L.H => ∑' v, D.term p.1 p.2 v :=
    funext fun p => (tsum_eq_finsum (D.support p.1 p.2)).symm
  rw [eq]
  exact Measurable.tsum m

def LocalDouble.adelic : measurableCocycles L.H := by
  let _ : MeasurableSpace L.H := borel L.H
  have : BorelSpace L.H := ⟨rfl⟩
  have left (x : L.H) : D.sum (1,x) = 0 := by
    apply finsum_eq_zero_of_forall_eq_zero
    intro v
    simp only [LocalDouble.term,map_one,(D.c v).property.2.1]
  have right (x : L.H) : D.sum (x,1) = 0 := by
    apply finsum_eq_zero_of_forall_eq_zero
    intro v
    simp only [LocalDouble.term,map_one,(D.c v).property.2.2.1]
  exact ⟨D.sum,D.measurable,left,right,D.identity,0,by simp [left]⟩

end
end ACSP.Kernel
