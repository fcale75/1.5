import ACSP.HurwitzFourier
import ACSP.ShearFixed
import Mathlib.Tactic.LinearCombination

/-! # An extra trivial quotient would give a descending lift

In the dual module W, the inverse image of S is Ω/S. Choosing
a preimage of the point mass at zero gives the required cocycle.
-/
namespace ACSP.Hurwitz
open Sp Sp.Parameter
noncomputable section
variable {F k G W : Type} [Field F] [Field k] [Group G]
    [AddCommGroup W] [Module k W]
    {ρ : G →* Functions F k ≃ₗ[k] Functions F k}
    {τ : G →* W ≃ₗ[k] W}

structure Extension (ρ : G →* Functions F k ≃ₗ[k] Functions F k)
    (τ : G →* W ≃ₗ[k] W) where
  q : Functions F k →ₗ[k] W
  p : W →ₗ[k] Functions F k
  kernel : q.ker = S F k
  exact : q.range = (S F k).comap p
  norm : ∀ f x, p (q f) x = f x + f (-x)
  incl : ∀ g f, q (ρ g f) = τ g (q f)
  proj : ∀ g w, p (τ g w) = ρ g (p w)
  d : W
  point : p d = delta F k

namespace Extension

variable (E : Extension ρ τ)
    (dif : ∀ g, ρ g (delta F k) - delta F k ∈ S F k)

include dif in
theorem representatives (g : G) : ∃ f, E.q f = τ g E.d - E.d := by
  change _ ∈ E.q.range
  rw [E.exact,Submodule.mem_comap,map_sub,E.proj,E.point]
  exact dif g

include dif in
theorem lift : ∃ L : Lift ρ, ∀ c, τ c E.d = E.d → L.u c ∈ S F k := by
  choose u hu using E.representatives dif
  refine ⟨⟨u,?_,?_⟩,?_⟩
  · intro g h
    rw [← E.kernel,LinearMap.mem_ker,map_sub,map_add,E.incl,hu,hu,hu,map_mul,
      LinearEquiv.mul_apply,map_sub]
    abel
  · intro g x
    rw [← E.norm,hu,map_sub,E.proj,E.point]
    rfl
  · intro c h
    change u c ∈ S F k
    rw [← E.kernel,LinearMap.mem_ker,hu,h,sub_self]

end Extension

theorem no_extension_at_three [CharP k 2]
    {ρ : GroupSp (Fin 3) (ZMod 3) →* Functions (ZMod 3) k ≃ₗ[k] Functions (ZMod 3) k}
    {τ : GroupSp (Fin 3) (ZMod 3) →* W ≃ₗ[k] W}
    {ψ : ZMod 3 → kˣ} (add : ∀ a b, ψ (a+b) = ψ a * ψ b) (nt : ∃ t, ψ t ≠ 1)
    (act : ∀ i f, ρ (exchange (ZMod 3) i) f = partialFourier ψ i f)
    (dif : ∀ g, ρ g (delta (ZMod 3) k) - delta (ZMod 3) k ∈ S (ZMod 3) k)
    (bar : τ negation = 1) : IsEmpty (Extension ρ τ) := by
  constructor
  intro E
  obtain ⟨L,h⟩ := E.lift dif
  exact lift_at_three add nt act L (h _ (by rw [bar]; rfl))

end
end ACSP.Hurwitz

/-! # The quotient of the even functions by S

The sum 1 + [-I] maps Ω onto S. For an even function,
evaluation at zero transforms by a character. The upper shears
fix the point mass and normally generate Sp₆, so this character is trivial.
-/
namespace ACSP.Hurwitz
open Sp Sp.Parameter
noncomputable section
variable {F k : Type} [Field F] [Field k]

def symmetrize (F k : Type) [Field F] [Field k] :
    Functions F k →ₗ[k] Functions F k where
  toFun f x := f x + f (-x)
  map_add' f g := by ext x; simp only [Pi.add_apply]; abel
  map_smul' c f := by ext x; simp [mul_add]

variable [CharP k 2]
local notation "N" => symmetrize F k
local notation "J" => GroupSp (Fin 3) F

theorem range_S [Fintype F] (two : (2 : F) ≠ 0) :
    (N).range = S F k := by
  classical
  apply le_antisymm
  · rintro _ ⟨f,rfl⟩
    exact ⟨by simp [symmetrize,CharTwo.add_self_eq_zero],
      fun x => by simp [symmetrize,add_comm]⟩
  intro f hf
  let e := Fintype.equivFin (Space F)
  refine ⟨fun x => if e x < e (-x) then f x else 0,?_⟩
  ext x
  change (if e x < e (-x) then f x else 0) +
    (if e (-x) < e (- -x) then f (-x) else 0) = f x
  rw [neg_neg,← hf.2 x]
  rcases lt_trichotomy (e x) (e (-x)) with h|h|h
  · simp [h,h.not_gt]
  · have z : x = 0 := by
      have h' : (2 : F) • x = 0 := by
        rw [two_smul]
        exact neg_eq_iff_add_eq_zero.mp (e.injective h).symm
      exact smul_right_injective (Space F) two (h'.trans (smul_zero _).symm)
    simp [z,hf.1]
  · simp [h,h.not_gt]

variable {ρ : GroupSp (Fin 3) F →* Functions F k ≃ₗ[k] Functions F k}
    (neg : ∀ f x, ρ negation f x = f (-x))

include neg in
omit [CharP k 2] in
theorem commute_norm (g : J) (f : Functions F k) :
    (N) (ρ g f) = ρ g ((N) f) := by
  have eq (v : Functions F k) : (N) v = v + ρ negation v := by
    ext x
    exact congrArg (v x + ·) (neg v x).symm
  rw [eq,eq,map_add,← LinearEquiv.mul_apply,← map_mul,← negation_central,map_mul,
    LinearEquiv.mul_apply]

theorem norm_zero (f : Functions F k) :
    (N) f = 0 ↔ ∀ x, f x = f (-x) := by
  constructor
  · intro h x
    have e : f x + f (-x) = 0 := congrFun h x
    exact (eq_neg_of_add_eq_zero_left e).trans (CharTwo.neg_eq _)
  intro h
  ext x
  exact (congrArg (· + f (-x)) (h x)).trans (CharTwo.add_self_eq_zero _)

omit [CharP k 2] in
theorem delta_zero : delta F k 0 = 1 := by simp [delta]

theorem delta_even : (N) (delta F k) = 0 :=
  (norm_zero _).mpr fun x => by
    unfold delta
    split <;> split <;> simp_all

variable [Fintype F] (two : (2 : F) ≠ 0)

include neg two in
theorem scale_origin (g : J) (f : Functions F k) (hf : (N) f = 0) :
    ρ g f 0 = f 0 * ρ g (delta F k) 0 := by
  have mem : f - f 0 • delta F k ∈ S F k := by
    refine ⟨?_,(norm_zero _).mp ?_⟩
    · simp [delta_zero]
    rw [map_sub,map_smul,delta_even,hf,smul_zero,sub_zero]
  rw [← range_S two] at mem
  obtain ⟨b,hb⟩ := mem
  have e := congrArg (fun y => ρ g y 0) hb
  change ρ g ((N) b) 0 = ρ g (f - f 0 • delta F k) 0 at e
  rw [← commute_norm neg,map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at e
  apply sub_eq_zero.mp
  rw [← e]
  simp [symmetrize,CharTwo.add_self_eq_zero]

variable (upper_fix : ∀ B : Matrix (Fin 3) (Fin 3) F, ∀ h : B.IsSymm,
    ρ (upper B h) (delta F k) = delta F k)

include neg two upper_fix in
theorem delta_difference (g : J) : ρ g (delta F k) - delta F k ∈ S F k := by
  let a : J →* k :=
    { toFun x := ρ x (delta F k) 0
      map_one' := by rw [map_one]; exact delta_zero
      map_mul' := by
        intro x y
        rw [map_mul,LinearEquiv.mul_apply,mul_comm]
        exact scale_origin neg two _ _ (by rw [commute_norm neg,delta_even,map_zero]) }
  have full : a.ker = ⊤ := by
    apply top_unique
    rw [← normal_generation]
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨B,h,rfl⟩
    exact MonoidHom.mem_ker.mpr ((congrFun (upper_fix B h) 0).trans delta_zero)
  have e : ρ g (delta F k) 0 = 1 := MonoidHom.mem_ker.mp (show g ∈ a.ker by rw [full]; trivial)
  refine ⟨by rw [Pi.sub_apply,e,delta_zero,sub_self],(norm_zero _).mp ?_⟩
  rw [map_sub,commute_norm neg,delta_even,map_zero,sub_self]

end
end ACSP.Hurwitz

/-! # Lifting the evaluation cocycle using H²(Sp₆,k) = 0

Choose representatives independently for each element. Their defect
is even. Its value at zero is an ordinary scalar two-cocycle, so it
can be removed by changing each representative by a point mass.
-/
namespace ACSP.Hurwitz
open Sp Sp.Parameter
noncomputable section
variable {F k : Type} [Field F] [Field k]

def VanishingTwo (G k : Type) [Group G] [Field k] : Prop :=
  ∀ b : G → G → k, (∀ g h r, b (g*h) r + b g h = b g (h*r) + b h r) →
    ∃ c : G → k, ∀ g h, b g h = c (g*h) - (c g + c h)

variable {ρ : GroupSp (Fin 3) F →* Functions F k ≃ₗ[k] Functions F k}
    (neg : ∀ f x, ρ negation f x = f (-x))
    [Fintype F] [CharP k 2] (two : (2 : F) ≠ 0)
    (upper_fix : ∀ B : Matrix (Fin 3) (Fin 3) F, ∀ h : B.IsSymm,
      ρ (upper B h) (delta F k) = delta F k)
local notation "N" => symmetrize F k
local notation "J" => GroupSp (Fin 3) F

include neg two upper_fix in
theorem lift_exists (h2 : VanishingTwo (J) k) : Nonempty (Lift ρ) := by
  have diff := delta_difference neg two upper_fix
  have d0 (g : J) : ρ g (delta F k) 0 = 1 := by
    have e : ρ g (delta F k) 0 - delta F k 0 = 0 := (diff g).1
    exact (sub_eq_zero.mp e).trans delta_zero
  have pre (g : J) : ∃ u, (N) u = ρ g (delta F k) - delta F k := by
    rw [← range_S two] at diff
    exact diff g
  choose u hu using pre
  let D (g h : J) := u (g*h) - (u g + ρ g (u h))
  have even (g h : J) : (N) (D g h) = 0 := by
    unfold D
    rw [map_sub,map_add,commute_norm neg,hu,hu,hu,map_mul,LinearEquiv.mul_apply,map_sub]
    abel
  have assoc (g h r : J) : D (g*h) r + D g h = D g (h*r) + ρ g (D h r) := by
    unfold D
    rw [mul_assoc,map_mul,LinearEquiv.mul_apply,map_sub,map_add]
    abel
  have coc (g h r : J) : D (g*h) r 0 + D g h 0 = D g (h*r) 0 + D h r 0 := by
    have e := congrFun (assoc g h r) 0
    rw [Pi.add_apply,Pi.add_apply,scale_origin neg two g _ (even h r),d0,mul_one] at e
    exact e
  obtain ⟨c,hc⟩ := h2 (fun g h => D g h 0) coc
  let v (g : J) := u g - c g • delta F k
  have hv (g : J) : (N) (v g) = ρ g (delta F k) - delta F k := by
    unfold v
    rw [map_sub,map_smul,delta_even,smul_zero,sub_zero,hu]
  refine ⟨⟨v,?_,fun g x => congrFun (hv g) x⟩⟩
  intro g h
  refine ⟨?_,(norm_zero _).mp ?_⟩
  · have b := hc g h
    unfold D at b
    simp only [v,map_sub,map_smul,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,delta_zero,
      d0,smul_eq_mul,mul_one] at b ⊢
    linear_combination b
  · rw [map_sub,map_add,commute_norm neg,hv,hv,hv,map_mul,LinearEquiv.mul_apply,map_sub]
    abel

end
end ACSP.Hurwitz

/-! # The representation obtained by adjoining a lift of the point mass -/
namespace ACSP.Hurwitz
open Sp Sp.Parameter
noncomputable section
variable {F k : Type} [Field F] [Field k]

abbrev Lower (F k : Type) [Field F] [Field k] := Functions F k ⧸ S F k
abbrev Extra (F k : Type) [Field F] [Field k] := Lower F k × k

namespace Lift
variable {ρ : GroupSp (Fin 3) F →* Functions F k ≃ₗ[k] Functions F k}
    (L : Lift ρ) (neg : ∀ f x, ρ negation f x = f (-x))
    [Fintype F] [CharP k 2] (two : (2 : F) ≠ 0)

local notation "N" => symmetrize F k
local notation "J" => GroupSp (Fin 3) F
local notation "quotS" => Submodule.mkQ (S F k)

include neg two in
theorem stable (g : J) (f : Functions F k) (hf : f ∈ S F k) : ρ g f ∈ S F k := by
  rw [← range_S two] at hf ⊢
  obtain ⟨u,rfl⟩ := hf
  exact ⟨_,commute_norm neg g u⟩

def lower (g : J) : Lower F k →ₗ[k] Lower F k :=
  (S F k).mapQ (S F k) (ρ g).toLinearMap (fun f hf => stable neg two g f hf)

def op (g : J) : Extra F k →ₗ[k] Extra F k :=
  let fst := LinearMap.fst k (Lower F k) k
  let snd := LinearMap.snd k (Lower F k) k
  (((lower neg two g).comp fst) + snd.smulRight (quotS (L.u g))).prod snd

theorem op_apply (g : J) (f : Functions F k) (c : k) :
    L.op neg two g (quotS f,c) = (quotS (ρ g f + c • L.u g),c) := by
  rw [map_add,map_smul]
  rfl

theorem op_mul (g h : J) (x : Extra F k) :
    L.op neg two (g*h) x = L.op neg two g (L.op neg two h x) := by
  obtain ⟨x,c⟩ := x
  obtain ⟨f,rfl⟩ := (S F k).mkQ_surjective x
  have eq : quotS (L.u (g*h)) = quotS (L.u g + ρ g (L.u h)) :=
    (Submodule.Quotient.eq _).mpr (L.cocycle g h)
  rw [L.op_apply,L.op_apply,L.op_apply,map_mul,LinearEquiv.mul_apply,map_add (ρ g),
    map_smul (ρ g)]
  simp only [map_add,map_smul] at eq ⊢
  rw [eq,smul_add]
  congr 1
  abel

theorem op_one (x : Extra F k) : L.op neg two 1 x = x := by
  have h := L.cocycle 1 1
  rw [one_mul,map_one] at h
  change L.u 1 - (L.u 1 + L.u 1) ∈ S F k at h
  rw [← sub_sub,sub_self,zero_sub] at h
  have e : quotS (L.u 1) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr
    ((S F k).neg_mem_iff.mp h)
  obtain ⟨x,c⟩ := x
  obtain ⟨f,rfl⟩ := (S F k).mkQ_surjective x
  rw [L.op_apply,map_one,map_add,map_smul,e,smul_zero,add_zero]
  rfl

def moduleAction : J →* Extra F k ≃ₗ[k] Extra F k where
  toFun g :=
    { L.op neg two g with
      invFun := L.op neg two g⁻¹
      left_inv := fun x => by erw [← L.op_mul,inv_mul_cancel,L.op_one]
      right_inv := fun x => by
        change L.op neg two g (L.op neg two g⁻¹ x) = x
        rw [← L.op_mul,mul_inv_cancel,L.op_one] }
  map_one' := LinearEquiv.ext (L.op_one neg two)
  map_mul' g h := LinearEquiv.ext (L.op_mul neg two g h)

theorem action_center (descent : L.u negation ∈ S F k) :
    L.moduleAction neg two negation = 1 := by
  apply LinearEquiv.ext
  rintro ⟨x,c⟩
  obtain ⟨f,rfl⟩ := (S F k).mkQ_surjective x
  change L.op neg two negation (quotS f,c) = (quotS f,c)
  rw [L.op_apply,map_add,map_smul,
    show quotS (L.u negation) = 0 from (Submodule.Quotient.mk_eq_zero _).mpr descent,
    smul_zero,add_zero]
  congr 1
  apply (Submodule.Quotient.eq _).mpr
  rw [← range_S two]
  refine ⟨f,?_⟩
  ext x
  simp [symmetrize,neg,sub_eq_add_neg,CharTwo.neg_eq,add_comm]

def down : Extra F k →ₗ[k] Functions F k :=
  let m := (S F k).liftQ (N) (by
    intro f hf
    exact LinearMap.mem_ker.mpr ((norm_zero f).mpr hf.2))
  m.comp (LinearMap.fst k _ _) + (LinearMap.snd k _ _).smulRight (delta F k)

omit [Fintype F] in
theorem down_apply (f : Functions F k) (c : k) :
    down (quotS f,c) = (N) f + c • delta F k := rfl

def extension : Extension ρ (L.moduleAction neg two) where
  q := (quotS).prod 0
  p := down
  kernel := by
    ext f
    change (quotS f,(0:k)) = 0 ↔ _
    rw [Prod.mk_eq_zero,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,and_iff_left rfl]
  exact := by
    ext x
    obtain ⟨x,c⟩ := x
    obtain ⟨f,rfl⟩ := (S F k).mkQ_surjective x
    rw [Submodule.mem_comap,down_apply]
    have mem : (N) f ∈ S F k := by rw [← range_S two]; exact (N).mem_range_self _
    rw [(S F k).add_mem_iff_right mem]
    constructor
    · rintro ⟨u,h⟩
      have z : (0:k) = c := congrArg Prod.snd h
      rw [← z,zero_smul]
      exact (S F k).zero_mem
    intro h
    have z : c * delta F k 0 = 0 := h.1
    rw [delta_zero,mul_one] at z
    rw [z]
    exact ⟨f,rfl⟩
  norm f x := by
    change down (quotS f,(0:k)) x = _
    rw [down_apply,zero_smul,add_zero]
    rfl
  incl g f := by
    change (quotS (ρ g f),(0:k)) = L.op neg two g (quotS f,0)
    rw [L.op_apply,zero_smul,add_zero]
  proj g x := by
    obtain ⟨x,c⟩ := x
    obtain ⟨f,rfl⟩ := (S F k).mkQ_surjective x
    have im : (N) (L.u g) = ρ g (delta F k) - delta F k := funext (L.image g)
    change down (L.op neg two g (quotS f,c)) = _
    rw [L.op_apply,down_apply,down_apply,map_add,map_smul,commute_norm neg,im,
      map_add,map_smul,smul_sub]
    abel
  d := (0,1)
  point := by
    rw [← map_zero (quotS),down_apply,map_zero,zero_add,one_smul]

end Lift
end
end ACSP.Hurwitz
