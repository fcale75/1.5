import ACSP.UnitGenerators

/-!
# The inducing ratio of the lifted form at a degree-one place

Identify the prime residue field with Z/p. Lift the residue basis,
apply the principal series argument and transport the parameters
back to the original residue field. This retains the actual inducing
character of the diagonal torus for local Galois compatibility.
-/
namespace ACSP.Balls
open Matrix Picard Picard.GLTwo ClassSet OddDivision Filter Topology Weil
open scoped Matrix
noncomputable section

variable {T A k K V : Type} [Group T] [TopologicalSpace T] [Group A]
    [Field k] [NormedField K] [IsUltrametricDist K] [AddCommGroup V] [Module K V]
    {Δ : Subgroup T} {Γ U : Subgroup A} {v : OddPlace T k Δ}
    {m : ℕ} {inc : GL (Fin 2) v.P →* A} {σ : order K →+* k}
    {z : Classes Γ U → K} {e : T →* A}
    {ρ : GL (Fin 2) v.P →* V ≃ₗ[K] V} {x : V}
    {p : ℕ} [Fact p.Prime]

theorem OddPlace.kernel (a : v.O) (ha : v.red a = 0) :
    (⟨_,v.int⟩ : v.O) ∣ a := by
  refine ⟨⟨_,v.ker a ha⟩,Subtype.ext ?_⟩
  change a.val = v.π.val * (v.π.inv * a.val)
  rw [← mul_assoc,v.π.val_inv,one_mul]

omit [IsUltrametricDist K] in
theorem transport_layer (E : ZMod p ≃+* v.F)
    (unif : v.π.val = (p:v.P)) {d : Fin 2 → v.F} {φ : v.F → Kˣ}
    (act : ∀ (h : GL (Fin 2) v.P) X, h.val = entry (v.depth m) X →
      ρ h x = (φ (trace (diagonal d * v.red.mapMatrix X)) : K) • x) :
    GLTwo.Layer m (E.symm.toRingHom.comp v.red) (φ ∘ E) (E.symm ∘ d) ρ x := by
  have pi : (⟨_,v.int⟩ : v.O) = (p:v.O) := Subtype.ext (by rw [Subring.coe_natCast]; exact unif)
  intro h X eq
  rw [act h X (by rw [OddPlace.depth,pi]; exact eq)]
  have tr : E (trace (diagonal (E.symm ∘ d) * (E.symm.toRingHom.comp v.red).mapMatrix X)) =
      trace (diagonal d * v.red.mapMatrix X) := by
    simp only [trace,diag_apply,diagonal_mul,Function.comp_apply,RingHom.mapMatrix_apply,
      Matrix.map_apply,RingHom.comp_apply,RingEquiv.toRingHom_eq_coe,RingEquiv.coe_toRingHom,
      map_sum,map_mul,RingEquiv.apply_symm_apply]
  rw [Function.comp_apply,tr]

variable [TopologicalSpace v.P] [IsTopologicalRing v.P] [T2Space v.P] [CompactSpace v.O]
    [TotallyDisconnectedSpace v.P] [IsAlgClosed K] [CharZero K]

theorem FullCharacter.inducing (c : FullCharacter z v m inc σ)
    (D : AtLevel e U v m inc) (F : LocalFactor (v := v) z inc ρ x) (nx : x ≠ 0)
    (card : Fintype.card v.F = p) (unif : v.π.val = (p:v.P))
    (lim : Tendsto (fun n : ℕ => v.π.val^n) atTop (𝓝 0))
    (sm : ∀ y, IsLocallyConstant (fun g => ρ g y))
    (irr : ∀ W, Stable ρ W → W ≠ ⊥ → W = ⊤) :
    ∃ y : V, y ≠ 0 ∧ ∃ B : Series v.O ρ y, ∃ a b : v.F, a ≠ b ∧
      TwoLines.InducingRatio p (2*m) c.φ a b (GLTwo.quotient B.χ) := by
  let E := ZMod.ringEquivOfPrime v.F (Fact.out : p.Prime) card
  let r := E.symm.toRingHom.comp v.red
  have units (a) (h : r a ≠ 0) : IsUnit a :=
    D.matrices.units _ (fun ha => h (by change E.symm (v.red a) = 0; rw [ha,map_zero]))
  have kernel (a) (h : r a = 0) : (p:v.O) ∣ a := by
    have he : (⟨_,v.int⟩ : v.O) = (p:v.O) := Subtype.ext (by rw [Subring.coe_natCast]; exact unif)
    rw [← he]
    exact v.kernel a (E.symm.injective (h.trans (map_zero E.symm).symm))
  have add (a b) : (c.φ ∘ E) (a+b) = (c.φ ∘ E) a * (c.φ ∘ E) b := by
    rw [Function.comp_apply,map_add,c.add]
    rfl
  obtain ⟨u,nu⟩ := c.nt
  have nt : ∃ a, (c.φ ∘ E) a ≠ 1 := ⟨E.symm u,by rw [Function.comp_apply,E.apply_symm_apply]; exact nu⟩
  obtain ⟨y,d,ny,reg,act⟩ := c.component D F nx
  obtain ⟨S,cp,one,gen⟩ := v.generators D.matrices.units
  rw [unif] at lim
  obtain ⟨B,a,b,ne,ratio⟩ := series_for v.val units kernel (unif ▸ v.π.ne_zero) lim cp one gen
    add nt sm irr ny (E.symm.injective.comp reg) (transport_layer (v := v) E unif act)
  refine ⟨y,ny,B,E a,E b,E.injective.ne ne,?_⟩
  intro s n hs
  rw [ratio s n hs,Function.comp_apply,Function.comp_apply,map_nsmul,map_nsmul]

end
end ACSP.Balls
