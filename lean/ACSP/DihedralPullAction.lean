import ACSP.DihedralSummandSign
import ACSP.DihedralPlaneSign

/-! # Pulling the two reflections back to the original group

The two compact open levels are independent. Properness over the
auxiliary adelic group makes the preimage of the compact image of U
compact. This permits a different auxiliary lattice for each pair.
-/
namespace ACSP.Arithmetic.Dihedral
open Kernel Topology
attribute [local instance] Kernel.conjugation
noncomputable section
variable {R G T A : Type} [Group R] [Group G] [Group T] [Group A]
    [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace A] [IsTopologicalGroup A]
    {ρ : R →* G} {U : OpenSubgroup G} {σ : T →* A} {V : OpenSubgroup A} {η : G →* A}
    {ι : R →* T}

namespace ArithmeticLift

theorem exists_over [T2Space G] [TotallyDisconnectedSpace G]
    [T2Space A] [TotallyDisconnectedSpace A]
    (cp : IsCompact (U : Set G)) (cv : IsCompact (V : Set A)) (full : DenseRange σ)
    (ct : Continuous η) (eq : ∀ x, σ (ι x) = η (ρ x)) :
    ∃ w : ArithmeticLift ρ U σ V η, ∀ x, w.F (j ρ U x) = j σ V (ι x) := by
  let P := (U.toSubgroup.map η).comap (p σ V)
  have c : IsCompact (P : Set (GroupOf σ V)) :=
    (properties σ V cv full).2.2.isCompact_preimage (cp.image ct)
  have sub (x : lattice ρ U) : j σ V (ι x.val) ∈ P := by
    change σ (ι x.val) ∈ U.toSubgroup.map η
    exact ⟨ρ x.val,x.property,(eq _).symm⟩
  obtain ⟨f,cf,hf⟩ := extend_lattice ρ U cp ((j σ V).comp ι) P c sub
  have a : Continuous (p σ V ∘ f) := (projection_continuous _ _).comp cf
  have b : Continuous (η ∘ p ρ U) := ct.comp (projection_continuous _ _)
  refine ⟨⟨f,cf,?_⟩,hf⟩
  exact congrFun ((rational_dense ρ (cosetAction ρ U)).equalizer a b
    (funext fun x => (congrArg (p σ V) (hf x)).trans (eq x)))

variable (w : ArithmeticLift ρ U σ V η) (rat : ∀ x, w.F (j ρ U x) = j σ V (ι x))

include rat in
theorem map_inside (S : Subgroup R) (x : (p ρ U).ker) (hx : x ∈ inside ρ U S) :
    w.onKer x ∈ inside σ V (S.map ι) := by
  let B := ((S.map ι).map (j σ V)).topologicalClosure
  have sub : (S.map (j ρ U)).topologicalClosure ≤ B.comap w.F := by
    apply Subgroup.topologicalClosure_minimal
    · rintro _ ⟨y,hy,rfl⟩
      exact Subgroup.le_topologicalClosure _ ⟨ι y,⟨y,hy,rfl⟩,(rat y).symm⟩
    exact (Subgroup.isClosed_topologicalClosure _).preimage w.cont
  exact sub hx

variable {k : Type} [Field k] {S J : Subgroup R}
    {κ : (p ρ U).ker →* ℤˣ} {χ : (p σ V).ker →* ℤˣ}

def pullAction (rat : ∀ x, w.F (j ρ U x) = j σ V (ι x))
    (sign : ∀ x, χ (w.onKer x) = κ x)
    (d : ReflectedAction χ (inside σ V (S.map ι)) (inside σ V (J.map ι)) k) :
    ReflectedAction κ (inside ρ U S) (inside ρ U J) k where
  f := d.f.comp w.onKer
  lc := d.lc.comp_continuous w.continuous_onKer
  sign x := (d.sign _).trans (by rw [sign])
  s := d.s
  t := d.t
  left := d.left
  right := d.right
  distinct := d.distinct
  first x hx := d.first _ (w.map_inside rat S x hx)
  second x hx := d.second _ (w.map_inside rat J x hx)

end ArithmeticLift
end
end ACSP.Arithmetic.Dihedral
