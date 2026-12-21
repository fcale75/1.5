import ACSP.WeilNormalized

/-!
# A direct construction of the local Weil action in characteristic two

Choose normalized operators for g and its inverse. Their product
is normalized for one, hence is the identity. Cancellation now
gives uniqueness of the normalized operator for every g and proves
multiplicativity. This constructs a genuine smooth representation.
-/
namespace ACSP.Sp.Parameter
open Matrix Weil
noncomputable section
variable {k I P : Type} [Field k] [NontriviallyNormedField P] [CharZero P]
    [Fintype I] [DecidableEq I] {ψ : Multiplicative P →* kˣ}
    {lc : IsLocallyConstant (fun a : P => ψ (.ofAdd a))}
    {O : Subring P} {φ : Test k I P}

omit [CharZero P] [DecidableEq I] in
theorem center_factor (m : Vec I P) (t : P) (f : Test k I P) :
    S lc m t f = (ψ (.ofAdd t) : k) • op lc m f := by
  obtain ⟨u,y,rfl⟩ := Sp.split m
  apply Subtype.ext
  funext x
  rw [op,apply_pair,Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,
    apply_pair,zero_add,ofAdd_add,map_mul,Units.val_mul,mul_assoc]

namespace Datum
variable [CharP k 2] (D : Datum O lc φ) (i : I)

def operator (g : GroupSp I P) := (D.exists_map i g).choose

theorem normalized (g : GroupSp I P) : Normalized lc g (D.operator i g) :=
  (D.exists_map i g).choose_spec

theorem right (g : GroupSp I P) :
    (D.operator i g).comp (D.operator i g⁻¹) = LinearMap.id :=
  D.id_of_normal (mul_inv_cancel g ▸ ((D.normalized i g).comp (D.normalized i g⁻¹)))

theorem left (g : GroupSp I P) :
    (D.operator i g⁻¹).comp (D.operator i g) = LinearMap.id :=
  D.id_of_normal (inv_mul_cancel g ▸ ((D.normalized i g⁻¹).comp (D.normalized i g)))

theorem agrees {g : GroupSp I P} {T : Test k I P →ₗ[k] Test k I P} (t : Normalized lc g T) :
    D.operator i g = T := by
  have e : (D.operator i g⁻¹).comp T = LinearMap.id :=
    D.id_of_normal (inv_mul_cancel g ▸ (D.normalized i g⁻¹).comp t)
  calc
    D.operator i g = (D.operator i g).comp ((D.operator i g⁻¹).comp T) := by
      rw [e,LinearMap.comp_id]
    _ = T := by rw [← LinearMap.comp_assoc,D.right,LinearMap.id_comp]

def weil : GroupSp I P →* Test k I P ≃ₗ[k] Test k I P where
  toFun g := LinearEquiv.ofLinearMap (D.operator i g) (D.operator i g⁻¹)
    (D.right i g) (D.left i g)
  map_one' := LinearEquiv.ext fun f => LinearMap.congr_fun (D.id_of_normal (D.normalized i 1)) f
  map_mul' g h := LinearEquiv.ext fun f =>
    LinearMap.congr_fun (D.agrees i ((D.normalized i g).comp (D.normalized i h))) f

theorem covariance : Covariant lc (D.weil i) := by
  intro g v t
  apply LinearEquiv.ext
  intro f
  rw [LinearEquiv.mul_apply,LinearEquiv.mul_apply,center_factor v t,center_factor (act g v) t,
    map_smul]
  exact congrArg ((ψ (.ofAdd t) : k) • ·) ((D.normalized i g).intertwine v f)

theorem smooth (f : Test k I P) : IsLocallyConstant (fun g => D.weil i g f) :=
  (D.covariance i).smooth D.nt i D.sd D.half D.ball f

include D i in
theorem exists_unique_weil :
    ∃! ω : GroupSp I P →* Test k I P ≃ₗ[k] Test k I P, Covariant lc ω :=
  ⟨D.weil i,D.covariance i,fun _ cov => cov.unique (D.covariance i) D.nt φ D.ball.one⟩

end Datum
end
end ACSP.Sp.Parameter
