import ACSP.DihedralMeetingObstruction

/-! # From a given linear character to the two reflection images

Here the sign is specified in advance. There is no restriction on the
abelianization of the congruence kernel.
-/
namespace ACSP.Arithmetic.Dihedral
noncomputable section
variable {C k : Type} [Group C] [TopologicalSpace C] [Field k]
    {κ : C →* ℤˣ} {S T : Subgroup C}

structure ReflectedAction (κ : C →* ℤˣ) (S T : Subgroup C) (k : Type) [Field k] where
  f : C →* Aff k
  lc : IsLocallyConstant f
  sign : ∀ x, lin (f x) = ((κ x).val : k)
  s : Aff k
  t : Aff k
  left : lin s = -1
  right : lin t = -1
  distinct : shift t ≠ shift s
  first : ∀ x ∈ S, Commute (f x) s
  second : ∀ x ∈ T, Commute (f x) t

def ReflectedAction.pair (d : ReflectedAction κ S T k)
    (h : ∃ x ∈ S, κ x = -1) (j : ∃ x ∈ T, κ x = -1) : Pair κ S T k := by
  have act (x : C) (z : k) : κ x • z = lin (d.f x) * z := by
    rw [d.sign,Units.smul_def,zsmul_eq_mul]
  have step (x : C) (g : Aff k) (comm : Commute (d.f x) g) (neg : lin g = -1) :
      shift (d.f x) + κ x • shift g = shift g - shift (d.f x) := by
    have e := congrArg shift comm.eq
    rw [shift_mul,shift_mul,neg,neg_one_mul,← sub_eq_add_neg] at e
    rwa [act]
  exact {
    a := shift ∘ d.f
    lc := d.lc.comp shift
    mul := fun x y => by simp only [Function.comp_apply,map_mul,shift_mul,act]
    u := shift d.s
    v := shift d.t
    ne := d.distinct
    first := fun x hx => step x _ (d.first x hx) d.left
    second := fun x hx => step x _ (d.second x hx) d.right
    sign₀ := h
    sign₁ := j }

theorem ReflectedAction.images (r : ℕ) [Fact r.Prime] [Fact (2 < r)] [CharP k r]
    (d : ReflectedAction κ S T k) (lc : IsLocallyConstant κ)
    (h : ∃ x ∈ S, κ x = -1) (j : ∃ x ∈ T, κ x = -1) : Distinguishes r κ S T := by
  obtain ⟨q,a,b,l,s,e,diff,i,j⟩ := Pair.images r (d.pair h j) lc
  exact ⟨q,a,b,l,s,e,sub_ne_zero.mp (diff.symm ▸ one_ne_zero),i,j⟩

end
end ACSP.Arithmetic.Dihedral
