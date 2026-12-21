import ACSP.PicardOriginDegree

/-! # Writing classes as sums of point divisors

Bound the number of successive subtractions by choosing an effective
complement. The degree-zero correction to the bound changes at each step. -/
namespace ACSP.Inversion.ProjectivePair.Cech.PicardSystem
variable {G A : Type} [AddCommGroup G] [AddCommGroup A]

theorem divisor_sum (a : A) (δ : G →+ A) (eff : A → Prop)
    (negative : ∀ x, ¬ eff (-(a + δ x)))
    (add : ∀ {b c}, eff b → eff c → eff (b+c))
    (subtract : ∀ {b}, eff b → b ≠ 0 → ∃ x, eff (b - (a + δ x)))
    (twist : ∀ b, ∃ n : ℕ, eff (b + n • a)) (b : A) :
    ∃ (n : ℤ) (x : G), b = n • a + δ x := by
  have bound (m : ℕ) (t : A) (ht : eff t) (y : G) (hy : eff (-t + m • a + δ y)) :
      ∃ (j : ℕ) (x : G), t = j • a + δ x := by
    induction m generalizing t y with
    | zero =>
      by_cases h : t = 0
      · exact ⟨0,0,by simp [h]⟩
      obtain ⟨x,hx⟩ := subtract ht h
      apply (negative (x-y) _).elim
      convert add hx hy using 1
      rw [map_sub,zero_smul]
      abel
    | succ m ih =>
      by_cases h : t = 0
      · exact ⟨0,0,by simp [h]⟩
      obtain ⟨x,hx⟩ := subtract ht h
      have step : eff (-(t - (a + δ x)) + m • a + δ (y-x)) := by
        convert hy using 1
        rw [map_sub,succ_nsmul]
        abel
      obtain ⟨j,z,hz⟩ := ih _ hx _ step
      refine ⟨j+1,z+x,?_⟩
      rw [sub_eq_iff_eq_add.mp hz,succ_nsmul,map_add]
      abel
  obtain ⟨n,hn⟩ := twist b
  obtain ⟨m,hm⟩ := twist (-(b + n • a))
  obtain ⟨j,x,hx⟩ := bound m _ hn 0 (by simpa using hm)
  refine ⟨(j : ℤ) - n,x,?_⟩
  rw [sub_smul,natCast_zsmul,natCast_zsmul,← add_sub_cancel_right b (n • a),hx]
  abel

end ACSP.Inversion.ProjectivePair.Cech.PicardSystem
