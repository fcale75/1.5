import ACSP.OddForm
import ACSP.FrameBasis

/-!
# The archimedean signs for the unitary surfaces

Extending the given negative vector to an orthogonal basis and then
restricting to the first three coordinates preserves the signature.
In every rational frame the other two diagonal coefficients are
totally positive. The first one is the original coefficient.
-/
namespace ACSP.Hermitian.QuaternionModel
open Module Matrix
noncomputable section
variable {F D V : Type} [Field F] [CharZero F] [DivisionRing D] [StarRing D] [Algebra F D]
    [AddCommGroup V] [Module D V] [FiniteDimensional D V]
    {B : QuaternionModel F D} {H : Form D V} {σ : F →+* ℝ} {e : V} {a : F}
    (sig : Signature H σ e a) (norm : B.NormTheorem) {m : ℕ} (dim : 3 + m = finrank D V)

omit [FiniteDimensional D V] [CharZero F] in
theorem Signature.other (sig : Signature H σ e a) (τ : F →+* ℝ) (ne : τ ≠ σ) : 0 < τ a := by
  refine sig.2.2.2 τ ne e ?_ a sig.1
  intro zero
  have eq := sig.1
  rw [zero,show H.h 0 0 = 0 from map_zero (H.pairing 0)] at eq
  exact sig.nonzero ((algebraMap F D).injective (eq.symm.trans (map_zero _).symm))

include norm dim in
theorem Signature.plane :
    Signature (B.hermitian (sig.diagonal m ∘ Sum.inl)) σ (basis D 0) a := by
  obtain ⟨f,hf,eq⟩ := sig.normal_form B norm dim
  let j := f.toLinearMap.comp (pad (Fin m) (I := Fin 3) (D := D))
  have inj : Function.Injective j := by
    intro x y h
    have e := f.injective h
    exact funext fun i => congrFun e (.inl i)
  have first : j (basis D 0) = e := by
    have pad_eq : pad (Fin m) (basis D 0) = Pi.basisFun D _ (Sum.inl 0) := by
      funext i
      cases i <;> simp [pad,basis,Pi.basisFun_apply,Pi.single_apply]
    exact (congrArg f pad_eq).trans hf
  have pair (x y : Fin 3 → D) :
      H.h (j x) (j y) = (B.hermitian (sig.diagonal m ∘ Sum.inl)).h x y :=
    (eq _ _).trans (B.pair_pad (sig.diagonal m) _ _)
  refine ⟨by rw [← pair,first,sig.1],sig.2.1,?_,?_⟩
  · intro x nx perp b hb
    apply sig.2.2.1 (j x) ((map_ne_zero_iff j inj).mpr nx) _ b ((pair x x).trans hb)
    rw [← first,pair,perp]
  intro τ ne x nx b hb
  exact sig.2.2.2 τ ne (j x) ((map_ne_zero_iff j inj).mpr nx) b ((pair x x).trans hb)

theorem Signature.frame {d : Fin 3 → Fˣ}
    (h : Signature (B.hermitian d) σ (basis D 0) a) (z : B.PlaneFrame d) :
    ∃ b : Fin 3 → Fˣ, (∀ i j, (B.hermitian d).h (z.vectors i) (z.vectors j) =
        algebraMap F D ((gramMatrix b).val i j)) ∧
      (b 0).val = a ∧ σ (b 0).val < 0 ∧
      (∀ i, i ≠ 0 → 0 < σ (b i).val) ∧ (∀ τ : F →+* ℝ, τ ≠ σ → ∀ i, 0 < τ (b i).val) := by
  obtain ⟨b,gram⟩ := frame_gram z
  have diag (i : Fin 3) : (B.hermitian d).h (z.vectors i) (z.vectors i) =
      algebraMap F D (b i).val := by simpa [gramMatrix] using gram i i
  have first : (b 0).val = a := (algebraMap F D).injective ((diag 0).symm.trans h.1)
  have nz : ∀ i, z.vectors i ≠ 0 := (z.independent (B.first_norm d)).ne_zero
  refine ⟨b,gram,first,first.symm ▸ h.2.1,fun i ni => h.2.2.1 _ (nz i) ?_ _ (diag i),
    fun τ ne i => h.2.2.2 τ ne _ (nz i) _ (diag i)⟩
  change (B.hermitian d).h (z.vectors i) (z.vectors 0) = 0
  rw [gram]
  simp [gramMatrix,ni]

end
end ACSP.Hermitian.QuaternionModel
