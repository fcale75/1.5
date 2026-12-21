import ACSP.TorusQuotientAlgebra

/-! # The action of the inverse limit on smooth torus representations

For a vector fixed by J, use the projection to k[T/J]. Two vectors
can be treated at a common level by intersecting their stabilizers. -/
namespace ACSP.Picard.TorusAlgebra
open CosetInduction
noncomputable section
variable {T k V W : Type} [CommGroup T] [TopologicalSpace T]
    [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    {J K : OpenSubgroup T}
local notation "Q" J:max => T ⧸ OpenSubgroup.toSubgroup J
local notation "A" J:max => MonoidAlgebra k (T ⧸ OpenSubgroup.toSubgroup J)


variable (ρ : T →* V ≃ₗ[k] V) (sm : Smooth ρ)

theorem act_map (σ : T →* W ≃ₗ[k] W) (sn : Smooth σ) (f : V →ₗ[k] W)
    (hf : ∀ g v, f (ρ g v) = σ g (f v)) (z : limitRing T k) (x : V) :
    f (act ρ sm z x) = act σ sn z (f x) := by
  let L := stabilizes ρ sm x
  have hx : ∀ g ∈ L, ρ g x = x := fun _ h => h
  have hy : ∀ g ∈ L, σ g (f x) = f x := fun g h => by rw [← hf,hx g h]
  rw [act_at ρ sm z hx,act_at σ sn z hy]
  induction z.val L using MonoidAlgebra.induction_linear with
  | zero => rw [apply_zero,apply_zero,map_zero]
  | add a b ha hb => rw [apply_add,apply_add,map_add,ha,hb]
  | single q c =>
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective q
    rw [apply_single,apply_single,map_smul,hf]

theorem act_commutes (z : limitRing T k) (t : T) (x : V) :
    ρ t (act ρ sm z x) = act ρ sm z (ρ t x) := by
  apply act_map ρ sm ρ sm (ρ t).toLinearMap
  intro g v
  change ρ t (ρ g v) = ρ g (ρ t v)
  rw [← LinearEquiv.mul_apply,← LinearEquiv.mul_apply,← map_mul,← map_mul,mul_comm]

theorem act_add (z : limitRing T k) (x y : V) :
    act ρ sm z (x+y) = act ρ sm z x + act ρ sm z y := by
  let L := stabilizes ρ sm x ⊓ stabilizes ρ sm y
  have hx : ∀ g ∈ L, ρ g x = x := fun _ h => h.1
  have hy : ∀ g ∈ L, ρ g y = y := fun _ h => h.2
  have hxy : ∀ g ∈ L, ρ g (x+y) = x+y := fun g h => by rw [map_add,hx g h,hy g h]
  rw [act_at ρ sm z hxy,act_at ρ sm z hx,act_at ρ sm z hy]
  induction z.val L using MonoidAlgebra.induction_linear with
  | zero => rw [apply_zero,apply_zero,apply_zero,add_zero]
  | add a b ha hb => rw [apply_add,apply_add,apply_add,ha,hb,add_add_add_comm]
  | single q c =>
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective q
    rw [apply_single,apply_single,apply_single,map_add,smul_add]

theorem act_smul (z : limitRing T k) (c : k) (v : V) :
    act ρ sm z (c • v) = c • act ρ sm z v := by
  symm
  let f : V →ₗ[k] V := c • (LinearMap.id : V →ₗ[k] V)
  exact act_map ρ sm ρ sm f (fun g x => (map_smul (ρ g) c x).symm) z v

theorem apply_single_mul {x : V} (hx : ∀ g ∈ J, ρ g x = x) (g : T) (c : k) (b : A J) :
    applyAt ρ J hx (MonoidAlgebra.single (QuotientGroup.mk g) c * b) =
      c • ρ g (applyAt ρ J hx b) := by
  induction b using MonoidAlgebra.induction_linear with
  | zero => rw [mul_zero,apply_zero,map_zero,smul_zero]
  | add a b ha hb => rw [mul_add,apply_add,apply_add,ha,hb,map_add,smul_add]
  | single q d =>
    obtain ⟨t,rfl⟩ := QuotientGroup.mk_surjective q
    rw [MonoidAlgebra.single_mul_single,apply_single]
    change applyAt ρ J hx (MonoidAlgebra.single (QuotientGroup.mk (g*t)) (c*d)) = _
    rw [apply_single,map_mul,LinearEquiv.mul_apply,map_smul,mul_smul]

theorem act_mul (z w : limitRing T k) (x : V) :
    act ρ sm (z*w) x = act ρ sm z (act ρ sm w x) := by
  let L := stabilizes ρ sm x
  have hx : ∀ g ∈ L, ρ g x = x := fun _ h => h
  have hy : ∀ g ∈ L, ρ g (act ρ sm w x) = act ρ sm w x :=
    fun g h => by rw [act_commutes,hx g h]
  rw [act_at ρ sm _ hx,act_at ρ sm z hy]
  change applyAt ρ L hx (z.val L * w.val L) = _
  induction z.val L using MonoidAlgebra.induction_linear with
  | zero => rw [zero_mul,apply_zero,apply_zero]
  | add a b ha hb => rw [add_mul,apply_add,apply_add,ha,hb]
  | single q c =>
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective q
    rw [apply_single_mul,apply_single,act_at ρ sm w hx]

def action : limitRing T k →+* Module.End k V where
  toFun z := { toFun := act ρ sm z, map_add' := act_add ρ sm z, map_smul' := act_smul ρ sm z }
  map_mul' z w := LinearMap.ext (act_mul ρ sm z w)
  map_add' z w := by
    apply LinearMap.ext
    intro v
    exact apply_add ρ (J := stabilizes ρ sm v) (x := v) (fun _ h => h) (z.val _) (w.val _)
  map_zero' := by
    apply LinearMap.ext
    intro v
    exact apply_zero ρ (J := stabilizes ρ sm v) (x := v) (fun _ h => h)
  map_one' := by
    apply LinearMap.ext
    intro v
    have hv : ∀ g ∈ stabilizes ρ sm v, ρ g v = v := fun _ h => h
    change applyAt ρ (stabilizes ρ sm v) hv
      (MonoidAlgebra.single (QuotientGroup.mk (1:T)) 1) = v
    rw [apply_single,map_one,one_smul]
    rfl

def center (T k : Type) [CommGroup T] [TopologicalSpace T] [Field k] :
    SmoothCenter T k (limitRing T k) where
  act := fun ρ sm => action ρ sm
  commutes := fun ρ sm => act_commutes ρ sm
  natural := fun ρ σ sm sn => act_map ρ sm σ sn

end
end ACSP.Picard.TorusAlgebra
