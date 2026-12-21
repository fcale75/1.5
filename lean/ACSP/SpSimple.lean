import ACSP.Transverse

/-!
# Simplicity of the symplectic group modulo its center

A noncentral g has an orthogonal pair x,z with gx not orthogonal
to z. Otherwise g is diagonal in the standard basis, and applying
the same property to the sums of pairs of basis vectors makes it
scalar. In a quotient killing g the families for gx and z would
commute. The transverse calculation then kills the entire group.
-/
namespace ACSP.Sp
open Matrix
open scoped Matrix

variable {I P : Type*} [Fintype I] [DecidableEq I] [Field P]

theorem central_of_orthogonal (g : GroupSp I P)
    (keep : ∀ z x : Vec I P, form z x = 0 → form z (act g x) = 0) :
    g ∈ Subgroup.center (GroupSp I P) := by
  have column (i j : I ⊕ I) : act g (basis P j) i = g.val i j := by
    unfold act basis
    rw [mulVec_single_one]
    rfl
  have off (i j : I ⊕ I) (ne : i ≠ j) : g.val i j = 0 := by
    rw [← column,← partner i (act g (basis P j))]
    apply keep
    rw [partner]
    simp [basis,ne]
  have diag (i j : I ⊕ I) : g.val i i = g.val j j := by
    by_cases e : i = j
    · rw [e]
    let z := J I P *ᵥ basis P i - J I P *ᵥ basis P j
    have diff (y : Vec I P) : form z y = y i - y j := by
      unfold z form
      rw [sub_dotProduct]
      exact congrArg₂ (· - ·) (partner i y) (partner j y)
    have h := keep z (basis P i + basis P j) (by rw [diff]; simp [basis,e,Ne.symm e])
    have sum : act g (basis P i + basis P j) = act g (basis P i) + act g (basis P j) :=
      mulVec_add _ _ _
    rw [diff,sum,Pi.add_apply,Pi.add_apply,column,column,column,column,off i j e,
      off j i (Ne.symm e),add_zero,zero_add,sub_eq_zero] at h
    exact h
  rw [Subgroup.mem_center_iff]
  intro h
  apply Subtype.ext
  change h.val * g.val = g.val * h.val
  ext i j
  have left : (h.val * g.val) i j = h.val i j * g.val j j := by
    rw [mul_apply,Finset.sum_eq_single j]
    · exact fun l _ ne => by rw [off _ _ ne,mul_zero]
    · simp
  have right : (g.val * h.val) i j = g.val i i * h.val i j := by
    rw [mul_apply,Finset.sum_eq_single i]
    · exact fun l _ ne => by rw [off _ _ ne.symm,zero_mul]
    · simp
  rw [left,right,diag i j,mul_comm]

variable [CharZero P]

theorem normal_subgroup (N : Subgroup (GroupSp I P)) [N.Normal] :
    N ≤ Subgroup.center (GroupSp I P) ∨ N = ⊤ := by
  by_cases top : N = ⊤
  · exact Or.inr top
  left
  intro g hg
  apply central_of_orthogonal
  intro z x orth
  by_contra moves
  have e := full_of_moving (QuotientGroup.mk' N)
    ((QuotientGroup.eq_one_iff _).mpr hg) orth moves
  rw [QuotientGroup.ker_mk'] at e
  exact top e

theorem center_proper [Nonempty I] : Subgroup.center (GroupSp I P) ≠ ⊤ := by
  intro top
  obtain ⟨i⟩ := (inferInstance : Nonempty I)
  let j : I ⊕ I := Sum.inl i
  let x := basis P j
  let z := J I P *ᵥ x
  have one : form z x = 1 := (partner j x).trans (by simp [x,basis])
  have cm (a b : P) : Commute (trv z a) (trv x b) :=
    Subgroup.mem_center_iff.mp (show trv x b ∈ Subgroup.center (GroupSp I P) by
      rw [top]; trivial) _
  have eq : trv x 1 = 1 := kill_line (MonoidHom.id _) (by rw [one]; exact one_ne_zero
    : form z x ≠ 0) cm 1
  have h := trv_act x 1 z
  rw [eq,act_one,skew,one,one_mul,neg_smul,one_smul] at h
  have zx : x = 0 := neg_eq_zero.mp (add_left_cancel ((add_zero z).trans h)).symm
  rw [zx] at one
  simp [form] at one

theorem simple [Nonempty I] :
    IsSimpleGroup (GroupSp I P ⧸ Subgroup.center (GroupSp I P)) := by
  let Z := Subgroup.center (GroupSp I P)
  let p := QuotientGroup.mk' Z
  have onto := QuotientGroup.mk'_surjective Z
  have : Nontrivial (GroupSp I P ⧸ Z) := QuotientGroup.nontrivial_iff.mpr center_proper
  constructor
  intro N nN
  rcases normal_subgroup (N.comap p) with h|h
  · left
    apply bot_unique
    intro y hy
    obtain ⟨g,rfl⟩ := onto y
    exact (QuotientGroup.eq_one_iff g).mpr (h hy)
  · right
    exact Subgroup.comap_injective onto (h.trans (Subgroup.comap_top p).symm)

end ACSP.Sp
