import ACSP.SmoothDetection

/-!
# A nonconstant restriction to a unipotent orbit has a nonzero frequency
-/
namespace ACSP.Balls
open ClassSet Frequency Multiplicative Filter Topology
noncomputable section
variable {P k : Type} [Field P] [Field k] [TopologicalSpace P] [IsTopologicalRing P]
    {ψ : P → kˣ} {l : P}

abbrev shifts (P k : Type) [Field P] [Field k] := action (A := Multiplicative P) (G := Multiplicative P) k (MonoidHom.id _)

def Test (ψ : P → kˣ) (l : P) (L : (Multiplicative P → k) →ₗ[k] k) : Prop :=
  ∀ r : P, ∀ y ∈ smoothPart (shifts P k),
    L (shifts P k (ofAdd r) y) = (ψ (r*l) : k) * L y

theorem shrink_add {t : ℕ} (lim : Tendsto (fun m : ℕ => (t:P)^m) atTop (𝓝 0))
    (a : Multiplicative P) : Tendsto (fun m : ℕ => a^(t^m)) atTop (𝓝 1) := by
  have pw (m : ℕ) : a^m = ofAdd ((m:P)*a.toAdd) := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ,ih,Nat.cast_succ,add_mul,one_mul]; rfl
  have e : (fun m : ℕ => a^(t^m)) = fun m => ofAdd ((t:P)^m*a.toAdd) := by
    funext m
    rw [pw,Nat.cast_pow]
  rw [e]
  have h := lim.mul_const a.toAdd
  rw [zero_mul] at h
  exact (continuous_ofAdd.tendsto 0).comp h

theorem line_test [IsAlgClosed k] (D : Sp.CharacterData ψ) {t : ℕ} (tk : (t:k) ≠ 0)
    (lim : Tendsto (fun m : ℕ => (t:P)^m) atTop (𝓝 0))
    {x : Multiplicative P → k} (sm : x ∈ smoothPart (shifts P k))
    {a : P} (move : x (ofAdd a) ≠ x 1) :
    ∃ l : P, l ≠ 0 ∧ ∃ L, Test ψ l L ∧ L x ≠ 0 := by
  let _ := D.compact
  have ne : shifts P k (ofAdd a) x ≠ x := by
    intro eq
    apply move
    simpa [shifts,action,right] using congrFun eq 1
  obtain ⟨χ,L,lc,nt,nz,eq⟩ := test_smooth (shifts P k) (fun _ _ => Commute.all _ _)
    tk (shrink_add lim) sm ne
  obtain ⟨l,hl⟩ := Duality.represent D.O ψ (χ ∘ ofAdd) D.lc D.add
    (lc.comp_continuous continuous_ofAdd) (fun r s => map_mul χ (ofAdd r) (ofAdd s))
    D.conductor D.nz D.lim
  refine ⟨l,?_,L,?_,nz⟩
  · rintro rfl
    exact nt ((hl a).trans (by rw [zero_mul,Duality.zero D.add]))
  intro r y hy
  rw [mul_comm r,← hl]
  exact eq _ y hy

end
end ACSP.Balls
