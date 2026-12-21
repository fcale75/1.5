import ACSP.TorusSmoothAction

/-! # The smooth centre of a commutative topological group

A natural action is uniquely recovered from its value on the identity
coset in each k[T/J]. No averaging and no restriction on the
characteristic of the field are needed. -/
namespace ACSP.Picard.TorusAlgebra
open CosetInduction
noncomputable section
variable {T k V W : Type} [CommGroup T] [TopologicalSpace T]
    [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    {J K : OpenSubgroup T}
local notation "Q" J:max => T ⧸ OpenSubgroup.toSubgroup J
local notation "A" J:max => MonoidAlgebra k (T ⧸ OpenSubgroup.toSubgroup J)


def origin (k : Type) [Field k] (J : OpenSubgroup T) : (Q J) →₀ k :=
  Finsupp.single (QuotientGroup.mk 1) 1

theorem translate (g : T) :
    perm J.toSubgroup k g (origin k J) = Finsupp.single (QuotientGroup.mk g) 1 := by
  rw [origin,basis]
  change Finsupp.single (QuotientGroup.mk (g*1)) (1:k) = _
  rw [mul_one]

theorem fixes_origin (g : T) (hg : g ∈ J) :
    perm J.toSubgroup k g (origin k J) = origin k J := by
  rw [translate,origin]
  have e : (QuotientGroup.mk g : Q J) = QuotientGroup.mk (1:T) := by
    rw [eq_comm,QuotientGroup.eq,inv_one,one_mul]
    exact hg
  rw [e]

theorem read_origin (a : A J) :
    applyAt (perm J.toSubgroup k) J (fixes_origin (k := k)) a = a.coeff := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => rw [apply_zero]; rfl
  | add a b ha hb => rw [apply_add,ha,hb]; rfl
  | single q c =>
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective q
    rw [apply_single,translate,Finsupp.smul_single,smul_eq_mul,mul_one]
    rfl

variable [IsTopologicalGroup T] {Z : Type} [CommRing Z] (C : SmoothCenter T k Z)

theorem act_origin (z : limitRing T k) (J : OpenSubgroup T) :
    action (perm J.toSubgroup k) (smooth _ J.isOpen) z (origin k J) = (z.val J).coeff := by
  exact (act_at _ (smooth _ J.isOpen) z (fixes_origin (J := J))).trans (read_origin _)

theorem action_ext {z w : limitRing T k}
    (h : ∀ J : OpenSubgroup T, action (perm J.toSubgroup k) (smooth _ J.isOpen) z =
      action (perm J.toSubgroup k) (smooth _ J.isOpen) w) : z = w := by
  apply Subtype.ext
  funext J
  apply MonoidAlgebra.coeff_injective
  rw [← act_origin,← act_origin,h]

def extract (z : Z) : limitRing T k := by
  refine ⟨fun J => MonoidAlgebra.ofCoeff (coefficients J.toSubgroup C J.isOpen z), ?_⟩
  intro J K h
  apply MonoidAlgebra.coeff_injective
  rw [← read_origin,apply_refine _ h]
  exact (fixed_action J.toSubgroup J.isOpen C (perm K.toSubgroup k)
    (smooth _ K.isOpen) z (v := origin k K) (fun g hg => fixes_origin g (h hg))).symm

theorem recover (ρ : T →* V ≃ₗ[k] V) (sm : Smooth ρ) (z : Z) :
    action ρ sm (extract C z) = C.act ρ sm z := by
  apply LinearMap.ext
  intro x
  exact (fixed_action (stabilizes ρ sm x).toSubgroup (stabilizes ρ sm x).isOpen C
    ρ sm z (v := x) (fun _ h => h)).symm

def toLimit : Z →+* limitRing T k where
  toFun := extract C
  map_zero' := by apply action_ext; intro J; rw [recover,map_zero,map_zero]
  map_one' := by apply action_ext; intro J; rw [recover,map_one,map_one]
  map_add' z w := by apply action_ext; intro J; rw [map_add,recover,recover,recover,map_add]
  map_mul' z w := by apply action_ext; intro J; rw [map_mul,recover,recover,recover,map_mul]

theorem unique (f : Z →+* limitRing T k)
    (h : ∀ J : OpenSubgroup T, ∀ z, action (perm J.toSubgroup k) (smooth _ J.isOpen) (f z) =
      C.act (perm J.toSubgroup k) (smooth _ J.isOpen) z) : f = toLimit C := by
  ext1 z
  apply action_ext
  intro J
  exact (h J z).trans (recover C _ _ z).symm

end
end ACSP.Picard.TorusAlgebra
