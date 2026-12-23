import ACSP.WeilTransport
import ACSP.WeilPerfectLift
import ACSP.ShearFixed

/-! The group of all Schrödinger intertwiners, with the symplectic
element recorded, gives a central extension. Take its derived group. -/
namespace ACSP.Sp.Parameter
open Matrix Weil
noncomputable section
variable {k I P : Type} [Field k] [NontriviallyNormedField P] [CharZero P]
    [Fintype I] [DecidableEq I] {ψ : Multiplicative P →* kˣ}
    {lc : IsLocallyConstant (fun a : P => ψ (.ofAdd a))}
    {O : Subring P} {φ : Test k I P}
local notation "V" => Test k I P

def transports (lc : IsLocallyConstant (fun a : P => ψ (.ofAdd a))) :
    Subgroup (GroupSp I P × (V ≃ₗ[k] V)) where
  carrier := {u | ∀ v t f, u.2 (S lc v t f) = S lc (act u.1 v) t (u.2 f)}
  one_mem' := by
    intro v t f
    change S lc v t f = S lc (act 1 v) t f
    rw [act_one]
  mul_mem' := by
    intro u w hu hw v t f
    change u.2 (w.2 (S lc v t f)) = S lc (act (u.1*w.1) v) t (u.2 (w.2 f))
    rw [hw,hu,act_mul]
  inv_mem' := by
    intro u hu v t f
    apply u.2.injective
    change u.2 (u.2.symm (S lc v t f)) = u.2 (S lc (act u.1⁻¹ v) t (u.2.symm f))
    rw [LinearEquiv.apply_symm_apply,hu,← act_mul,mul_inv_cancel,act_one,
      LinearEquiv.apply_symm_apply]

def transportBase (lc : IsLocallyConstant (fun a : P => ψ (.ofAdd a))) :
    transports lc (I := I) →* GroupSp I P :=
  (MonoidHom.fst _ _).comp (transports lc).subtype

def transportAction (lc : IsLocallyConstant (fun a : P => ψ (.ofAdd a))) :
    transports lc (I := I) →* (V ≃ₗ[k] V) :=
  (MonoidHom.snd _ _).comp (transports lc).subtype

theorem Datum.transports_onto (D : Datum O lc φ) (i : I) :
    Function.Surjective (transportBase lc (I := I)) := by
  intro g
  obtain ⟨T,h⟩ := D.transport i g
  exact ⟨⟨(g,T),fun v t f => DFunLike.congr_fun (h v t) f⟩,rfl⟩

omit [CharZero P] in
theorem Datum.transports_central (D : Datum O lc φ) :
    (transportBase lc (I := I)).ker ≤ Subgroup.center _ := by
  intro g hg
  have e : g.val.1 = 1 := hg
  have comm (v : Vec I P) (t : P) (f : V) :
      g.val.2 (S lc v t f) = S lc v t (g.val.2 f) := by rw [g.property,e,act_one]
  obtain ⟨z,hz⟩ := scalar lc D.nt g.val.2.toLinearMap comm φ D.ball.one
  have scale (f : V) : g.val.2 f = z • f := hz f
  apply Subgroup.mem_center_iff.mpr
  intro x
  apply Subtype.ext
  apply Prod.ext
  · change x.val.1 * g.val.1 = g.val.1 * x.val.1
    rw [e,mul_one,one_mul]
  · apply LinearEquiv.ext
    intro f
    change x.val.2 (g.val.2 f) = g.val.2 (x.val.2 f)
    rw [scale,map_smul,scale]

theorem Datum.perfect_transports (D : Datum O lc φ) (i : I) :
    Function.Surjective ((transportBase lc (I := I)).comp (commutator _).subtype) ∧
      Group.IsPerfect (commutator (transports lc (I := I))) := by
  have : Group.IsPerfect (GroupSp I P) := Sp.perfect
  exact Theta.perfect_lift _ (D.transports_onto i) D.transports_central

end
end ACSP.Sp.Parameter
