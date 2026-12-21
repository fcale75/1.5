import ACSP.WildResidualMatrix
import ACSP.TameTraceTransfer

/-! # Tameness at an odd prime only depends on residual Frobenius polynomials -/
namespace ACSP.FiniteIdeles
open NumberField IsDedekindDomain Hecke Matrix Filter QuadraticForms
noncomputable section
variable {F : Type} [Field F] [NumberField F]
    {v : HeightOneSpectrum (𝓞 F)} {p : ℕ}
local notation "K" => PadicAlgCl 2
local notation "R" => quadraticReciprocity F
variable {ρ σ : Galois F →* GL (Fin 2) (PadicAlgCl 2)}

def ResiduallyEqual (A B : GL (Fin 2) (PadicAlgCl 2)) : Prop :=
  ‖A.val.trace - B.val.trace‖ < 1 ∧ ‖A.val.det - B.val.det‖ < 1

theorem ResiduallyEqual.symm {A B : GL (Fin 2) (PadicAlgCl 2)} (h : ResiduallyEqual A B) :
    ResiduallyEqual B A := by
  unfold ResiduallyEqual
  rw [norm_sub_rev,norm_sub_rev B.val.det]
  exact h

theorem det_conjugate {A B : GL (Fin 2) (PadicAlgCl 2)} (h : IsConj A B) :
    B.val.det = A.val.det := by
  obtain ⟨u,rfl⟩ := isConj_iff.mp h
  rw [Units.val_mul,det_mul,Units.val_mul,det_mul,mul_comm _ A.val.det,mul_assoc,
    ← det_mul,← Units.val_mul,mul_inv_cancel,Units.val_one,det_one,mul_one]

def ResidualFrobenius (ρ σ : Galois F →* GL (Fin 2) (PadicAlgCl 2)) : Prop :=
  ∀ᶠ q in cofinite, ResiduallyEqual (ρ ((R).frob q)) (σ ((R).frob q))

theorem ResidualFrobenius.all
    (h : ResidualFrobenius ρ σ)
    (ct : ∀ i j, Continuous (fun g => (ρ g).val i j))
    (cs : ∀ i j, Continuous (fun g => (σ g).val i j))
    (g : Galois F) : ResiduallyEqual (ρ g) (σ g) := by
  have tr {τ : Galois F →* GL (Fin 2) K} (c : ∀ i j, Continuous (fun g => (τ g).val i j)) :
      Continuous (fun x => (τ x).val.trace) := by
    simp only [Matrix.trace_fin_two]
    exact (c 0 0).add (c 1 1)
  have cl : IsClosed {x | ResiduallyEqual (ρ x) (σ x)} := by
    have ball : IsClosed {x : K | ‖x‖ < 1} := by
      simpa only [Metric.ball,dist_zero_right] using IsUltrametricDist.isClosed_ball (0:K) 1
    exact (ball.preimage ((tr ct).sub (tr cs))).inter
      (ball.preimage ((continuous_matrix ct).matrix_det.sub (continuous_matrix cs).matrix_det))
  have dense := (R).toFrobeniusPlaces.dense h
  refine closure_minimal ?_ cl (dense g)
  rintro x ⟨w,hw,e⟩
  change ResiduallyEqual (ρ x) (σ x)
  unfold ResiduallyEqual
  rw [TwoLines.trace_eq (ρ.map_isConj e.symm),TwoLines.trace_eq (σ.map_isConj e.symm),
    det_conjugate (ρ.map_isConj e.symm),det_conjugate (σ.map_isConj e.symm)]
  exact hw

variable (prime : p.Prime) (odd : Odd p) (over : (p : 𝓞 F) ∈ v.asIdeal)

include prime odd over in
theorem residual_wild_order
    (ct : ∀ i j, Continuous (fun g => (ρ g).val i j))
    (g : (R).wild v) : ∃ m : ℕ, Odd m ∧ ρ g.val ^ m = 1 := by
  have : CompactSpace ((R).wild v) :=
    isCompact_iff_compactSpace.mp ((R).closed v).isCompact
  have op : Inertia.OddPowers ((R).wild v) := by
    apply Inertia.odd_powers_of_index
    intro N
    obtain ⟨n,h⟩ := (R).powers v p prime over N
    rw [h]
    exact odd.pow
  have lc := (R).smooth_at_odd prime odd over ρ ct
  obtain ⟨m,hm,h⟩ := op g _ ((lc.isOpen_fiber 1).mem_nhds (map_one _))
  refine ⟨m,hm,?_⟩
  change (ρ.comp ((R).wild v).subtype) (g^m) = 1 at h
  rw [_root_.map_pow] at h
  exact h

include prime odd over in
theorem ResidualFrobenius.kernel (h : ResidualFrobenius ρ σ)
    (ct : ∀ i j, Continuous (fun g => (ρ g).val i j))
    (cs : ∀ i j, Continuous (fun g => (σ g).val i j))
    {g : Galois F} (hg : g ∈ (R).wild v) (kill : ρ g = 1) : σ g = 1 := by
  obtain ⟨m,hm,pow⟩ := residual_wild_order prime odd over cs ⟨g,hg⟩
  have eq := (h.all ct cs g).symm
  unfold ResiduallyEqual at eq
  rw [kill,Units.val_one,trace_one,Fintype.card_fin,Nat.cast_ofNat,det_one] at eq
  exact Wild.odd_residual_identity _ hm pow eq.1 eq.2

include prime odd over in
theorem ResidualFrobenius.tame_iff (h : ResidualFrobenius ρ σ)
    (ct : ∀ i j, Continuous (fun g => (ρ g).val i j))
    (cs : ∀ i j, Continuous (fun g => (σ g).val i j)) :
    (R).wild v ≤ ρ.ker ↔ (R).wild v ≤ σ.ker := by
  have rev : ResidualFrobenius σ ρ := Filter.Eventually.mono h fun _ e => e.symm
  exact ⟨fun a _ b => h.kernel prime odd over ct cs b (a b),
         fun a _ b => rev.kernel prime odd over cs ct b (a b)⟩

end
end ACSP.FiniteIdeles
