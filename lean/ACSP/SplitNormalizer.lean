import ACSP.SplitTorusParameter

/-! # How the normalizer moves the coordinate subgroups

A nonzero entry in row r and column j forces the j-th character
before conjugation to be the r-th character afterwards.
-/
namespace ACSP.Picard.Sim
open Ball LocalInertia Filter Topology
open scoped Classical
noncomputable section
variable {I k : Type} [Field k] {t : ℕ} [Fact t.Prime]
local notation "T" => Torus ℚ_[t] I
local notation "W" => weil t
open Matrix
open scoped Matrix
local notation "G" => GroupAt ℚ_[t] I
local notation "D" => MonoidHom.range (diag (F := ℚ_[t]) (I := I))
variable {g : GroupAt ℚ_[t] I}

theorem coordinate_transport {a b : T} (eq : g * diag a = diag b * g)
    (i : I) {r j : Fin 3} (h : (g.2 i).val r j ≠ 0) : a.2 i j = b.2 i r := by
  have e : g.2 i * diagGL (a.2 i) = diagGL (b.2 i) * g.2 i :=
    congrFun (congrArg Prod.snd eq) i
  have v := congrArg (fun X : GL (Fin 3) ℚ_[t] => X.val r j) e
  rw [Units.val_mul,Units.val_mul,diagGL_val,diagGL_val,mul_diagonal,diagonal_mul,mul_comm] at v
  exact Units.ext (mul_right_cancel₀ h v)

theorem column_nonempty (g : G) (i : I) (j : Fin 3) :
    ∃ r, (g.2 i).val r j ≠ 0 := by
  by_contra! h
  have eq := congrArg (fun A : Matrix (Fin 3) (Fin 3) ℚ_[t] => A j j) (g.2 i).inv_val
  simp [Matrix.mul_apply,h] at eq

theorem normalizer_forward (hg : g ∈ Subgroup.normalizer (↑(D) : Set (G))) (a : T) :
    ∃ b : T, g * diag a = diag b * g := by
  obtain ⟨b,h⟩ := (Subgroup.mem_normalizer_iff.mp hg (diag a)).mp ⟨a,rfl⟩
  exact ⟨b,by rw [h,inv_mul_cancel_right]⟩

theorem normalizer_reverse (hg : g ∈ Subgroup.normalizer (↑(D) : Set (G))) (b : T) :
    ∃ a : T, g * diag a = diag b * g := by
  obtain ⟨a,h⟩ := (Subgroup.mem_normalizer_iff''.mp hg (diag b)).mp ⟨b,rfl⟩
  exact ⟨a,by rw [h,← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul]⟩

theorem row_unique (hg : g ∈ Subgroup.normalizer (↑(D) : Set (G))) (i : I) {r j l : Fin 3}
    (h : (g.2 i).val r j ≠ 0) (h' : (g.2 i).val r l ≠ 0) : j = l := by
  let u : ℚ_[t]ˣ := -1
  obtain ⟨b,e⟩ := normalizer_forward hg (diagonalUnit i j u)
  have f := (coordinate_transport e i h).trans (coordinate_transport e i h').symm
  by_contra ne
  have neg : (-1:ℚ_[t]) = 1 := by
    simpa [diagonalUnit,u,Ne.symm ne] using congrArg Units.val f
  exact one_ne_zero (neg_eq_self.mp neg)

theorem column_unique (hg : g ∈ Subgroup.normalizer (↑(D) : Set (G))) (i : I) {r q j : Fin 3}
    (h : (g.2 i).val r j ≠ 0) (h' : (g.2 i).val q j ≠ 0) : r = q := by
  let u : ℚ_[t]ˣ := -1
  obtain ⟨a,e⟩ := normalizer_reverse hg (diagonalUnit i r u)
  have f := (coordinate_transport e i h).symm.trans (coordinate_transport e i h')
  by_contra ne
  have neg : (-1:ℚ_[t]) = 1 := by
    simpa [diagonalUnit,u,Ne.symm ne] using congrArg Units.val f
  exact one_ne_zero (neg_eq_self.mp neg)

theorem normalizer_coordinate (hg : g ∈ Subgroup.normalizer (↑(D) : Set (G))) (i : I)
    {r j : Fin 3} (h : (g.2 i).val r j ≠ 0) (u : ℚ_[t]ˣ) :
    g * diag (diagonalUnit i j u) = diag (diagonalUnit i r u) * g := by
  obtain ⟨a,e⟩ := normalizer_reverse hg (diagonalUnit i r u)
  have ha : a = diagonalUnit i j u := by
    have c : g.1 * a.1 = 1 * g.1 := congrArg Prod.fst e
    refine Prod.ext (mul_left_cancel ((c.trans (one_mul _)).trans (mul_one _).symm))
      (funext fun l => funext fun q => ?_)
    obtain ⟨b,hb⟩ := column_nonempty g l q
    rw [coordinate_transport e l hb]
    by_cases same : l = i
    · subst l
      have iff : b = r ↔ q = j := by
        constructor
        · rintro rfl
          exact row_unique hg _ hb h
        rintro rfl
        exact column_unique hg _ hb h
      simp [diagonalUnit,iff]
    simp [diagonalUnit,same]
  rwa [ha] at e

end
end ACSP.Picard.Sim
