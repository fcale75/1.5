import ACSP.HurwitzMassModel

/-!
# Determining the upper right entries from the other blocks

Suppose the column for the mass at zero is known modulo the kernel
line, and the other columns are known exactly. The top quotient
and the kernel have the same character. Their composite defines the
square-zero operator used to compare the two candidate actions.
-/
namespace ACSP.Hurwitz.Corner
open Words Machine Presentation
noncomputable section

variable {k : Type} [Field k] {W : Rep.{0} k H}
    (N : W →ₗ[k] W) (nil : ∀ x, N (N x) = 0)
    (comm : ∀ g x, N (W.ρ g x) = W.ρ g (N x))

open Large

theorem determined [CharP k 2] (b : ℕ → W)
    (e : W →ₗ[k] k) (v : W) (nv : v ≠ 0) (ev : e v = 0)
    (unit : e (b 0) = 1) (away : ∀ i < 256, 4 ≤ i → e (b i) = 0)
    (chi : H → kˣ) (top : ∀ g x, e (W.ρ g x) = (chi g : k) * e x)
    (line : ∀ g, W.ρ g v = (chi g : k) • v)
    (known : ∀ (g : Gen) i, i < 256 → 4 ≤ i →
      W.ρ (PresentedGroup.of g) (b i) = decode b (largeColumn g i))
    (quotient : ∀ g : Gen, decode b (largeColumn g 0) - W.ρ (PresentedGroup.of g) (b 0)
      ∈ Submodule.span k {v})
    (multiples : ∀ (g : Gen) i, i < 4 → ∃ a : k, b i = a • b 0 ∧
      decode b (largeColumn g i) = a • decode b (largeColumn g 0)) :
    Columns64 b := by
  let D := e.smulRight v
  have sq : ∀ x, D (D x) = 0 := by
    intro x
    change e (e x • v) • v = 0
    rw [map_smul,ev,smul_zero,zero_smul]
  have central (g : H) (x : W) : D (W.ρ g x) = W.ρ g (D x) := by
    change e (W.ρ g x) • v = W.ρ g (e x • v)
    rw [top,map_smul,line,mul_comm,mul_smul]
  have mass : D (b 0) = v := by change e (b 0) • v = v; rw [unit,one_smul]
  choose a ha using (fun g => Submodule.mem_span_singleton.mp (quotient g))
  let u (g : Gen) := a g / (chi (PresentedGroup.of g) : k)
  have atZero (g : Gen) :
      change D (PresentedGroup.of g,Multiplicative.ofAdd (u g)) (b 0) =
        decode b (largeColumn g 0) := by
    change W.ρ (PresentedGroup.of g) (b 0 + u g • D (b 0)) = _
    rw [mass,map_add,map_smul,line,← mul_smul,show u g * (chi (PresentedGroup.of g) : k) =
      a g from div_mul_cancel₀ _ (Units.ne_zero _),ha,add_sub_cancel]
  have cols (g : Gen) (i : ℕ) (hi : i < 256) :
      change D (PresentedGroup.of g,Multiplicative.ofAdd (u g)) (b i) =
        decode b (largeColumn g i) := by
    by_cases h : i < 4
    · obtain ⟨t,ht,hc⟩ := multiples g i h
      rw [ht,map_smul,atZero,hc]
    have z : D (b i) = 0 := by
      change e (b i) • v = 0
      rw [away i hi (by omega),zero_smul]
    rw [change_apply,z,smul_zero,add_zero]
    exact known g i hi (by omega)
  have zero := corners D sq central b u (mass.symm ▸ nv) cols
  intro g i hi
  have m := cols g i hi
  simp only [zero,change_apply, toAdd_ofAdd,zero_smul,add_zero] at m
  cases g <;> exact m

end
end ACSP.Hurwitz.Corner
