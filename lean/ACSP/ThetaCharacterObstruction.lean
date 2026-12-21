import ACSP.ThetaDeterminant
import ACSP.CommonTorus

/-! # A noncongruence character detected on the rational subgroup itself

At the original level P the character acts on cohomology in degree one.
At Q use the representation on cohomology of the pullback. A common
diagonal element lifts to products of commutators separately at each
level. The pullback identity is required only on the intersection.
-/
namespace ACSP.Arithmetic.Dihedral
open Topology Levels
open scoped commutatorElement
noncomputable section
variable {S A : Type} [Group S] [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    {δ : S →* A}

open RankOne Module
variable {p : ℕ} [Fact p.Prime] {P Q : OpenSubgroup A}
    {k V M J : Type} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup M]
    [Fintype J] [Nonempty J]

structure Pullback (δ : S →* A) (χ : lattice δ P →* kˣ)
    (D : CommonTorus p P Q) (q : Translates p k V M J) where
  ρ : lattice δ Q →* V ≃ₗ[k] V
  map : Q.toSubgroup → M → M
  lc : ∀ m, IsLocallyConstant (fun g => map g m)
  diagonal : ∀ a i, map (D.second (torus a)) (q.rep i) =
    q.rep (oneCoordinate (reduceUnit a) J i)
  conjugate : ∀ (x : lattice δ Q) m v,
    ρ x (q.W m v) = q.W (map (atLevel δ Q.toSubgroup x) m) (ρ x v)
  pull : ∀ (x : lattice δ Q) (hx : x.val ∈ lattice δ P),
    ρ x q.ω = (χ ⟨x.val,hx⟩).val • q.ω

variable {χ : lattice δ P →* kˣ} {D : CommonTorus p P Q} {q : Translates p k V M J}

theorem Pullback.noncongruence [NeZero (2 : k)] (data : Pullback δ χ D q)
    (large : 3 < p) (d : DenseRange δ) (B : Set A) (op : IsOpen B) (one : 1 ∈ B) :
    ∃ z : lattice δ P, δ z.val ∈ B ∧ χ z ≠ 1 := by
  obtain ⟨b,hb⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  obtain ⟨a,rfl⟩ := lift_unit b
  let t := D.second (torus a)
  let O : Set Q.toSubgroup := ⋂ i, {g | data.map g (q.rep i) = data.map t (q.rep i)}
  have openO : IsOpen O :=
    isOpen_iInter_of_finite fun i => (data.lc (q.rep i)).isOpen_fiber _
  have mem : t ∈ O := Set.mem_iInter.mpr fun _ => rfl
  apply D.witness large d χ a O openO mem _ B op one
  intro x hx close hxp eq
  have odd := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  apply q.moved data.ρ odd hb x hx
  · intro i v
    have e : data.map (atLevel δ Q.toSubgroup x) (q.rep i) = data.map t (q.rep i) :=
      Set.mem_iInter.mp close i
    rw [data.conjugate,e,data.diagonal]
  rw [data.pull x hxp,eq,Units.val_one,one_smul]

end
end ACSP.Arithmetic.Dihedral
