import ACSP.DihedralFrameCoordinates

/-! # A positive line preserves the negative index at every real place -/
namespace ACSP.Hermitian.Form
noncomputable section
variable {D V : Type} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module D V]
    {H : Form D V}
open QuaternionModel Module
variable {F : Type} [Field F] [Algebra F D] (B : QuaternionModel F D)
    {σ : F →+* ℝ} {u : V} {a : F} (defi : B.definite)
local notation "ι" => algebraMap F D

include defi in
theorem added_positive (τ : F →+* ℝ) (x : V) (y : D) (ne : (x,y) ≠ (0 : V × D))
    (pos : x ≠ 0 → ∀ c : F, H.h x x = ι c → 0 < τ c)
    (c : F) (eq : H.addedLine.h (x,y) (x,y) = ι c) : 0 < τ c := by
  change H.h x x + y * star y = ι c at eq
  have hn := B.nrd_nonneg defi y τ
  rw [← B.nrd_scalar] at eq
  by_cases h : x = 0
  · subst x
    rw [Isotropic.zero_left,zero_add] at eq
    rw [← (ι).injective eq]
    refine lt_of_le_of_ne hn ?_
    intro e
    have t : B.nrd y = 0 := τ.injective (e.symm.trans (map_zero τ).symm)
    have f := B.nrd_scalar y
    rw [t,map_zero,eq_comm,mul_eq_zero] at f
    have z : y = 0 := f.elim id fun q => star_injective (q.trans (star_zero D).symm)
    exact ne (by rw [z]; rfl)
  have k := pos h (c - B.nrd y) (by rw [map_sub]; exact eq_sub_iff_add_eq.mpr eq)
  rw [map_sub] at k
  exact lt_of_le_of_lt hn (sub_pos.mp k)

include defi in
theorem added_signature (sig : Signature H σ u a) : Signature H.addedLine σ (u,0) a := by
  refine ⟨?_,sig.2.1,?_,?_⟩
  · change H.h u u + (0 : D) * star 0 = _
    rw [zero_mul,add_zero,sig.1]
  · rintro ⟨x,y⟩ ne perp
    change H.h x u + y * star 0 = 0 at perp
    rw [star_zero,mul_zero,add_zero] at perp
    exact added_positive B defi σ x y ne (fun hx => sig.2.2.1 x hx perp)
  rintro τ h ⟨x,y⟩ ne
  exact added_positive B defi τ x y ne (sig.2.2.2 τ h x)

end
end ACSP.Hermitian.Form
