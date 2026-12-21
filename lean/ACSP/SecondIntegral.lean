import ACSP.SecondAxis

/-! # Integrality of the three elements used in the second restriction -/
namespace ACSP.Sp
open Matrix Parameter Line Hermitian.QuaternionModel
noncomputable section
variable {K : Type} [Field K] (O : Subring K) {a : SL K →* GroupSp (Fin 3) K}

theorem ActsOnPair.integral (h : ActsOnPair 2 a) (g : SL K) (hg : ∀ i j, g.val i j ∈ O) :
    ∀ i j, (a g).val i j ∈ O := by
  apply (matrix_lattice O _).mpr
  intro x hx
  have p (j : Fin 3) (i : Fin 2) : pairAt j x i ∈ O := by
    fin_cases i
    · exact hx (.inl j)
    exact hx (.inr j)
  have q (j : Fin 3) (i : Fin 2) : pairAt j (act (a g) x) i ∈ O := by
    rw [h]
    split
    · change ∑ k, g.val i k * pairAt j x k ∈ O
      exact O.sum_mem fun k _ => O.mul_mem (hg i k) (p j k)
    exact p j i
  rintro (j|j)
  · exact q j 0
  exact q j 1

theorem integral_dilateOthers : ∀ i j, (dilateOthers (-1:Kˣ)).val i j ∈ O := by
  apply (matrix_lattice O _).mpr
  intro x hx j
  cases j with
  | inl j =>
    rw [dilateOthers,torus_left]
    apply O.mul_mem _ (hx _)
    fin_cases j <;> simp
  | inr j =>
    rw [dilateOthers,torus_right]
    apply O.mul_mem _ (hx _)
    fin_cases j <;> simp

end
end ACSP.Sp

namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel Picard Depth
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
noncomputable section

variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D}
    {t m n ℓ : ℕ} [Fact t.Prime] [Fact m.Prime] [Fact n.Prime] [Fact ℓ.Prime]
    {L M : LocalGroups (HeightOneSpectrum (𝓞 F))}

local notation "Pl" => HeightOneSpectrum (𝓞 F)

attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation
open Module SplitUnitary Sp.Line
variable {P : LocalGroups.LocalNorms (F := F) L}


attribute [local instance] FiniteIdeles.proper
open HamiltonSplit
open scoped Quaternion
variable {v : HeightOneSpectrum (𝓞 F)} (c : Integral B v) (d : Fin 3 → Fˣ)
local notation "Kᵥ" => v.adicCompletion F
local notation "Oᵥ" => v.adicCompletionIntegers F
local notation "Dᵥ" => B.completed v
local notation "σ" => algebraMap F (v.adicCompletion F)
local notation "Qᵥ" => B.localModel (algebraMap F (v.adicCompletion F))
local notation "dᵥ" => localDiagonal d (algebraMap F (v.adicCompletion F))

namespace FiniteIsometries
local notation "S" => factors B d
local notation "s" => standard B d
local notation "Q" => IsometryFactors.actions (factors B d) (standard B d)
local notation "M₀" => groups B d

theorem second_small (V : Set (M₀).H) (hV : V ∈ 𝓝 1) :
    ∀ᶠ w : Pl in cofinite, ∀ b : Integral B w,
    (∀ y ∈ w.adicCompletionIntegers F,
      (secondPlace b d).factor.incl (secondAxis b d (Line.n y)) ∈ V) ∧
    (secondPlace b d).factor.incl (secondAxis b d (weyl (w.adicCompletion F))) ∈ V ∧
    (secondPlace b d).factor.incl (dilateOthers (-1 : (w.adicCompletion F)ˣ)) ∈ V := by
  obtain ⟨W,sub,op,one⟩ := mem_nhds_iff.mp hV
  filter_upwards [(M₀).contains_integral op one,good_diagonal d] with w hw hd
  intro b
  let O := (w.adicCompletionIntegers F).toSubring
  have H (g : GroupSp (Fin 3) (w.adicCompletion F)) (m : ∀ i j, g.val i j ∈ O) :
      (secondPlace b d).factor.incl g ∈ V :=
    sub (hw _ ((second_integral b d hd g).mpr m))
  refine ⟨fun y hy => H _ ((second_pair b d).integral O _ ?_),
    H _ ((second_pair b d).integral O _ ?_),H _ (integral_dilateOthers O)⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> first | exact O.one_mem | exact O.zero_mem | exact hy
  intro i j
  fin_cases i <;> fin_cases j <;>
    first | exact O.one_mem | exact O.zero_mem | exact O.neg_mem O.one_mem

end FiniteIsometries

end
end ACSP.Arithmetic
