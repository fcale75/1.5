import ACSP.PrismAverage

/-!
# Vanishing of the cohomology of a ramified root character

Take continuous homogeneous cochains with discrete coefficients.
If a character is nontrivial on a compact normal subgroup whose
finite continuous quotient orders are units, the averaged prism
gives a primitive for every cocycle in every degree.
-/
namespace ACSP.Wild
variable {W : Type} [Group W] [TopologicalSpace W] {N : Subgroup W}
    {k : Type*} [Field k] {χ : W →* kˣ}

/-- Cochains of degree n have n+1 arguments. The primitive of a
degree-zero cocycle must vanish even on the empty list. -/
def Acyclic (χ : W →* kˣ) : Prop :=
  ∀ (n : ℕ) (f : List W → k), Smooth f → Equivariant χ f →
    (∀ xs, xs.length ≠ n+1 → f xs = 0) → d f = 0 →
    ∃ b : List W → k, Smooth b ∧ Equivariant χ b ∧ b [] = 0 ∧
      (∀ xs, xs.length ≠ n → b xs = 0) ∧ d b = f

theorem Average.character (A : Average N k) (lc : IsLocallyConstant χ)
    (nt : ∃ h ∈ N, χ h ≠ 1) : A.integral (fun a => (χ a.val : k)) = 0 := by
  obtain ⟨h,hh,ne⟩ := nt
  let f := fun a : N => (χ a.val : k)
  have eq := A.right f ((lc.comp_continuous continuous_subtype_val).comp Units.val) ⟨h,hh⟩
  have e : (fun y : N => f (y * ⟨h,hh⟩)) = (χ h : k) • f := by
    funext y
    simp [f,mul_comm]
  rw [e,map_smul,smul_eq_mul] at eq
  by_contra nz
  exact ne (Units.ext (mul_right_cancel₀ nz (eq.trans (one_mul _).symm)))

theorem Average.contract (A : Average N k) (lc : IsLocallyConstant χ)
    (nt : ∃ h ∈ N, χ h ≠ 1) (f : List W → k)
    (equiv : Equivariant χ f) (closed : d f = 0) :
    d (homotopy A f) = -f := by
  funext xs
  have e : (fun a : N => d (prism (a.val * ·) f) xs) =
      f xs • (fun a : N => (χ a.val : k)) - f xs • (1 : N → k) := by
    funext a
    have id := prism_identity (a.val * ·) f xs
    rw [closed,prism_zero,add_zero,equiv] at id
    rw [id,Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,smul_eq_mul,
      mul_one,mul_comm]
  unfold homotopy
  rw [integral_d A (fun a => prism (a.val * ·) f),e,map_sub,map_smul,map_smul,
    A.character lc nt,A.one,smul_zero,smul_eq_mul,mul_one,zero_sub]
  rfl

variable [IsTopologicalGroup W] [N.Normal] [CompactSpace N] [TotallyDisconnectedSpace N]

theorem acyclic (orders : ∀ H : OpenNormalSubgroup N,
    (Nat.card (N ⧸ H.toOpenSubgroup.toSubgroup) : k) ≠ 0)
    (lc : IsLocallyConstant χ) (nt : ∃ h ∈ N, χ h ≠ 1) : Acyclic χ := by
  obtain ⟨A⟩ := exists_average orders
  intro n f sm equiv len closed
  refine ⟨-homotopy A f,?_,?_,?_,?_,?_⟩
  · intro X _ L cont
    exact (smooth_homotopy A f sm X L cont).comp Neg.neg
  · intro g xs
    rw [Pi.neg_apply,Pi.neg_apply,equivariant_homotopy A orders χ f sm equiv g xs,mul_neg]
  · exact (congrArg Neg.neg (map_zero A.integral)).trans neg_zero
  · intro xs ne
    have z : (fun a : N => prism (a.val * ·) f xs) = 0 := funext (fun _ =>
      prism_length _ _ _ (fun ys h => len ys (by omega)))
    rw [Pi.neg_apply,homotopy,z,map_zero,neg_zero]
  funext xs
  have dz : d (0 : List W → k) xs = 0 := by simpa using d_sub (0 : List W → k) 0 xs
  rw [← zero_sub,d_sub,dz,A.contract lc nt f equiv closed,Pi.neg_apply,zero_sub,neg_neg]

end ACSP.Wild
