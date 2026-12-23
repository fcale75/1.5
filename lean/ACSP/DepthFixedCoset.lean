import ACSP.DepthTranslation

/-! # Every allowed coset indicator is fixed by the principal subgroup

Use covariance with the translations and modulations. The origin fixes
the normalization of the indicator of the zero coset.
-/
namespace ACSP.Sp.Parameter.Depth
open Matrix Weil
open scoped Matrix
noncomputable section
variable {I P : Type} [Fintype I] [DecidableEq I] [NontriviallyNormedField P]
    {O : Subring P} {c s : Pˣ} {t : P}
variable [CharZero P] [ProperSpace P] {k : Type} [Field k] [CharP k 2]
    {ψ : P → kˣ} (A : Base O ψ) (i : I)
local notation "W" => Test k I P
local notation "ω" => A.action i c
variable (h : Bounds O c s t) {g : GroupSp I P} (hg : Principal O t g)
    {f : Test k I P} (hf : Delta O c s f)

include h hg in
omit [CharZero P] [ProperSpace P] in
theorem move_pair {u v : I → P} (a : Large O s u) (b : Large O s v) :
    ∃ u' v', act g (Sum.elim u v) = Sum.elim u' v' ∧
      Small O c s (u'-u) ∧ Small O c s (v'-v) := by
  have m : Large O s (Sum.elim u v : Vec I P) := by
    rintro (j|j)
    · exact a j
    exact b j
  have e := h.moves hg m
  obtain ⟨u',v',eq⟩ := Sp.split (act g (Sum.elim u v))
  rw [eq] at e
  exact ⟨u',v',eq,fun j => e (.inl j),fun j => e (.inr j)⟩

include h hg hf
theorem fixed_delta : ω g f = f := by
  let z := ω g⁻¹ f
  have z0 : z.val 0 = 1 := by
    exact ((A.covariance i c).origin (A.nt (mul_ne_zero two_ne_zero c.ne_zero))
      (A.indicator I).one (A.indicator I).reflect g⁻¹ f hf.even).trans (hf.1 _ small_zero)
  have gz : ω g z = f := by
    unfold z
    rw [← LinearEquiv.mul_apply,← map_mul,mul_inv_cancel,map_one]
    rfl
  have hz : Delta O c s z := by
    apply delta_of_fixed A z0
    intro u v a b
    obtain ⟨u',v',e,l,r⟩ := move_pair h hg a (h.le b)
    have lu := large_add (h.le l) a
    have sv := small_add r b
    rw [sub_add_cancel] at lu sv
    apply (ω g).injective
    have q := A.covariance i c g (Sum.elim u v) 0
    rw [e] at q
    rw [Shift,← LinearEquiv.mul_apply,q,LinearEquiv.mul_apply,gz]
    exact delta_mixed A hf lu sv
  have eq : z = f := by
    apply Subtype.ext
    funext x
    by_cases a : Small O c s x
    · rw [hz.1 _ a,hf.1 _ a]
    rw [hz.2 _ a,hf.2 _ a]
  rwa [eq] at gz

theorem fixed_coset {y : I → P} (a : Large O s y) :
    ω g (Shift A c 0 y f) = Shift A c 0 y f := by
  obtain ⟨u,v,e,l,r⟩ := move_pair h hg (u := 0) (by simp [Large]) a
  rw [sub_zero] at l
  have q := A.covariance i c g (Sum.elim 0 y) 0
  rw [e] at q
  rw [Shift,← LinearEquiv.mul_apply,q,LinearEquiv.mul_apply,fixed_delta A i h hg hf]
  exact delta_translated A h hf l r a

end
end ACSP.Sp.Parameter.Depth
