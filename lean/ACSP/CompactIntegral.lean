import ACSP.ContractAverages

/-!
# Averaging locally constant functions with field coefficients

For a profinite group whose finite continuous quotients have order
invertible in k, construct a normalized invariant functional. Its
values on locally constant functions are invariant under continuous
group automorphisms. The linear extension to all functions is only
for convenience in writing finite identities.
-/
namespace ACSP.Wild
open Frequency

variable {X : Type*} [TopologicalSpace X] {N : Type} [TopologicalSpace N]
    {k : Type*} [Field k]

theorem curry [CompactSpace N] {f : X × N → k} (lc : IsLocallyConstant f) :
    IsLocallyConstant (fun x y => f (x,y)) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  let d := fun z : X × N => f z - f (x,z.2)
  have dl : IsLocallyConstant d := lc.sub
    (lc.comp_continuous (continuous_const.prodMk continuous_snd))
  have in0 : ({x} : Set X) ×ˢ (Set.univ : Set N) ⊆ {z | d z = 0} := by
    rintro ⟨a,b⟩ ⟨(rfl : a = x),_⟩
    exact sub_self _
  obtain ⟨U,W,op,_,hx,hw,eq⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ (dl.isOpen_fiber 0) in0
  filter_upwards [op.eventually_mem (hx (Set.mem_singleton x))] with a ha
  exact funext fun b => sub_eq_zero.mp (eq (show (a,b) ∈ U ×ˢ W from ⟨ha,hw (Set.mem_univ _)⟩))

def functions (N : Type) [TopologicalSpace N] (k : Type*) [Field k] : Submodule k (N → k) where
  carrier := {f | IsLocallyConstant f}
  zero_mem' := IsLocallyConstant.const 0
  add_mem' := fun hf hg => IsLocallyConstant.add hf hg
  smul_mem' := fun c _ hf => IsLocallyConstant.comp hf (c • ·)

variable [Group N] [IsTopologicalGroup N]

def shift (k : Type*) [Field k] (a : N) : functions N k →ₗ[k] functions N k where
  toFun f := ⟨fun y => f.val (y*a),IsLocallyConstant.comp_continuous f.property
    (continuous_id.mul continuous_const)⟩
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def action (N : Type) [Group N] [TopologicalSpace N] [IsTopologicalGroup N]
    (k : Type*) [Field k] : N →* (functions N k ≃ₗ[k] functions N k) where
  toFun a := LinearEquiv.ofLinearMap (shift k a) (shift k a⁻¹)
    (by ext f y; change f.val (y*a*a⁻¹) = f.val y; rw [mul_inv_cancel_right])
    (by ext f y; change f.val (y*a⁻¹*a) = f.val y; rw [inv_mul_cancel_right])
  map_one' := by
    apply LinearEquiv.ext
    intro f
    exact Subtype.ext (funext fun y => congrArg f.val (mul_one y))
  map_mul' := fun a b => LinearEquiv.ext (fun f =>
    Subtype.ext (funext fun y => congrArg f.val (mul_assoc y a b).symm))

theorem action_apply (a : N) (f : functions N k) (y : N) :
    (action N k a f).val y = f.val (y*a) := rfl

variable [CompactSpace N] [TotallyDisconnectedSpace N]
    (orders : ∀ H : OpenNormalSubgroup N, (Nat.card (N ⧸ H.toOpenSubgroup.toSubgroup) : k) ≠ 0)

omit [TotallyDisconnectedSpace N] in
theorem smooth (f : functions N k) : IsLocallyConstant (fun a => action N k a f) := by
  have lc : IsLocallyConstant (fun z : N × N => f.val (z.2*z.1)) :=
    IsLocallyConstant.comp_continuous f.property (continuous_snd.mul continuous_fst)
  rw [IsLocallyConstant.iff_eventually_eq]
  intro a
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp (curry lc) a] with b eq
  exact Subtype.ext eq

structure Average (N : Type) [TopologicalSpace N] [Group N] (k : Type*) [Field k] where
  integral : (N → k) →ₗ[k] k
  one : integral 1 = 1
  right : ∀ f : N → k, IsLocallyConstant f → ∀ g, integral (fun y => f (y*g)) = integral f

omit [IsTopologicalGroup N] [CompactSpace N] [TotallyDisconnectedSpace N] in
theorem constant_char : IsLocallyConstant (1 : N →* kˣ) := IsLocallyConstant.const _

include orders in
theorem exists_average : Nonempty (Average N k) := by
  let u : functions N k := ⟨1,IsLocallyConstant.const _⟩
  have nu : u ≠ 0 := fun e => one_ne_zero (congrFun (congrArg Subtype.val e) 1 : (1:k) = 0)
  have eig : Eigen (action N k) 1 u := by
    intro a
    rw [MonoidHom.one_apply,Units.val_one,one_smul]
    rfl
  have avg := compact_averages (action N k) 1 orders smooth constant_char
  obtain ⟨l,nz,h⟩ := (functional _ _ _).mp (occurs_of_eigen _ _ avg u nu eig)
  obtain ⟨L,e⟩ := l.exists_extend
  have ext (f : functions N k) : L f.val = l f := DFunLike.congr_fun e f
  refine ⟨⟨(l u)⁻¹ • L,?_,?_⟩⟩
  · change (l u)⁻¹ * L u.val = 1
    rw [ext,inv_mul_cancel₀ nz]
  intro f lc a
  let x : functions N k := ⟨f,lc⟩
  change (l u)⁻¹ * L (action N k a x).val = (l u)⁻¹ * L x.val
  rw [ext,ext,h,MonoidHom.one_apply,Units.val_one,one_mul]

include orders in
theorem Average.automorphism (A : Average N k) (e : MulAut N) (ct : Continuous e)
    {f : N → k} (lc : IsLocallyConstant f) : A.integral (f ∘ e) = A.integral f := by
  let x : functions N k := ⟨f,lc⟩
  let d := (A.integral.comp (LinearMap.funLeft k k e) - A.integral).comp (functions N k).subtype
  have form (z : functions N k) : d z = A.integral (z.val ∘ e) - A.integral z.val := rfl
  have fin := finite_of_smooth (smooth x) constant_char orders
  obtain ⟨y,eig,mod⟩ := average _ _ fin
  have fixed (g) : action N k g y = y := by simpa using eig g
  have zero : d y = 0 := by
    have const (a : N) : y.val a = y.val 1 := by
      have h := congrArg (fun z : functions N k => z.val 1) (fixed a)
      simpa only [action_apply,one_mul] using h
    rw [form,show y.val ∘ e = y.val by exact funext (fun a => (const _).trans (const a).symm),
      sub_self]
  have rel : y - x ∈ d.ker := by
    apply mod
    intro g
    have id : (action N k g x).val ∘ e = fun a => (f ∘ e) (a * e.symm g) := by
      funext a
      simp only [Function.comp_apply,action_apply,map_mul,MulEquiv.apply_symm_apply]
      rfl
    rw [LinearMap.mem_ker,map_sub,twist,MonoidHom.one_apply,inv_one,Units.val_one,
      one_smul,form,form,id,A.right _ (lc.comp_continuous ct),sub_eq_zero]
    exact congrArg (A.integral (f ∘ e) - ·) (A.right f lc g)
  rw [LinearMap.mem_ker,map_sub,zero,zero_sub,neg_eq_zero,form,sub_eq_zero] at rel
  exact rel

end ACSP.Wild
