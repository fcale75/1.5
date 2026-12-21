import ACSP.MilnorLocalSymbols

/-! # Six translates of the open set suffice for a regular multiplication law -/
namespace ACSP.Milnor
noncomputable section
variable {K L : Type} [Field K] [Field L]
variable {R : Type} [Group R]

/-- A point can be chosen simultaneously in six left translates of U. -/
def SixTranslates (U : Set R) (S : Subgroup R) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ d ∈ S, ∀ e ∈ S, ∀ f ∈ S,
    ∃ z ∈ U, a*z ∈ U ∧ b*z ∈ U ∧ d*z ∈ U ∧ e*z ∈ U ∧ f*z ∈ U

theorem SixTranslates.pair {U : Set R} {S : Subgroup R}
    (h : SixTranslates U S) (g : R) (hg : g ∈ S) : ∃ u ∈ U, g*u ∈ U := by
  obtain ⟨u,hu,hg',_⟩ := h g hg g hg g hg g hg g hg
  exact ⟨u,hu,hg'⟩

theorem SixTranslates.choice {U : Set R} {S : Subgroup R} (h : SixTranslates U S)
    {g k : R} (hg : g ∈ S) (hk : k ∈ S) (u : R → R) (inside : ∀ x ∈ S, u x ∈ S) :
    ∃ z ∈ U, k*z ∈ U ∧ (g*k)*z ∈ U ∧ (u g)⁻¹*(k*z) ∈ U ∧ (u k)⁻¹*z ∈ U ∧
      (u (g*k))⁻¹*z ∈ U := by
  obtain ⟨z,hz,a,b,d,e,f⟩ := h k hk _ (S.mul_mem hg hk)
    _ (S.mul_mem (S.inv_mem (inside _ hg)) hk)
    _ (S.inv_mem (inside _ hk)) _ (S.inv_mem (inside _ (S.mul_mem hg hk)))
  exact ⟨z,hz,a,b,by rwa [← mul_assoc],e,f⟩

theorem Law.translate_integral (B : Law K R) (J : AddSubgroup (KTwo K))
    {S : Subgroup R} {U : Set R} (sub : U ⊆ S) (many : SixTranslates U S)
    (good : ∀ g ∈ U, ∀ k ∈ U, g*k ∈ U → B.c g k ∈ J)
    {u : R → R} (hu : ∀ g ∈ S, u g ∈ U ∧ g*u g ∈ U)
    (g : R) (hg : g ∈ S) (k : R) (hk : k ∈ S) : (B.translate u).c g k ∈ J := by
  obtain ⟨z,hz,a,b,d,e,f⟩ := many.choice hg hk u (fun x hx => sub (hu x hx).1)
  have hj := S.mul_mem hg hk
  apply B.translate_mem u g k z J
  · exact good _ (hu g hg).2 _ d (by simpa [mul_assoc] using b)
  · exact good _ (hu g hg).1 _ d (by simpa using a)
  · exact good _ (hu k hk).2 _ e (by simpa [mul_assoc] using a)
  · exact good _ (hu k hk).1 _ e (by simpa using hz)
  · exact good _ (hu _ hj).2 _ f (by simpa [mul_assoc] using b)
  · exact good _ (hu _ hj).1 _ f (by simpa using hz)

variable [TopologicalSpace R] [IsTopologicalGroup R] {P : Type} [NontriviallyNormedField P]

theorem Law.translate_regular (B : Law P R) {U : Set R} (many : SixTranslates U ⊤)
    (reg : RegularOn B U) {u : R → R} (cu : Continuous u)
    (good : ∀ g, u g ∈ U ∧ g*u g ∈ U) :
    localSymbols (fun p : R × R => (B.translate u).c p.1 p.2) := by
  rintro ⟨g,k⟩
  obtain ⟨z,hz,a,b,d,e,f⟩ := many.choice (g := g) (k := k) trivial trivial u (fun _ _ => trivial)
  have q := regular_difference reg cu good (f := Prod.fst) (t := fun p : R × R => p.2*z)
    continuous_fst (continuous_snd.mul continuous_const) (g,k) d a (by simpa [mul_assoc] using b)
  have r := regular_difference reg cu good (f := Prod.snd) (t := fun _ : R × R => z)
    continuous_snd continuous_const (g,k) e hz a
  have s := regular_difference reg cu good (f := fun p : R × R => p.1*p.2)
    (t := fun _ => z) continuous_mul continuous_const (g,k) f hz b
  change (fun p : R × R => (B.translate u).c p.1 p.2) ∈ symbolsAt (g,k)
  simp_rw [B.translate_eq u _ _ z]
  exact (symbolsAt (g,k)).sub_mem ((symbolsAt _).add_mem q r) s

end
end ACSP.Milnor
