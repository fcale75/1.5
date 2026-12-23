import ACSP.HurwitzColumnProjection

/-!
# Point masses in the extension

Start with the adjoined vector. For each nonzero orbit take
one point mass in the lower quotient. End with the mass at zero
in that quotient, which generates the fixed line. Expand each
coordinate on the four powers of the polynomial generator.
-/

namespace ACSP.Hurwitz.FiniteModel
open Module FixedLine
noncomputable section
variable {F k : Type} [Field F] [Fintype F] [Field k]

open Sp Matrix
local notation "J₃" => GroupSp (Fin 3) F
local notation "M₃" => Matrix (Fin 3) (Fin 3) F

open Sp.Parameter

variable {G : Type} [Group G] [CharP k 2]


open LevelSpace Words Presentation Machine
local notation "K" => ZMod 5
variable {N : Subgroup H} [N.Normal] (R : Reduction N G)
    (C : CentralQuotient K G) (D : Formulas K k) {t : k} (root : t^2+t+1 = 0)

variable (a : k) (x : ℕ → Space K)

def liftMass (k : Type) [Field k] (x : ℕ → Space K) (j : ℕ) : Extra K k :=
  if j = 0 then (0,1) else lowerMap K k (Pi.single (x j) 1)

def bitsFive (i : ℕ) : Extra K k := a^(i%4) • liftMass k x (i/4)

omit [CharP k 2] in
theorem bits_powers (poly : a^4 = 1+a) (i : ℕ) (hi : i < 256) :
    a • bitsFive a x i = if i%4 = 3 then bitsFive a x (i-3) + bitsFive a x (i-2)
      else bitsFive a x (i+1) :=
  Corner.powers (W := Rep.trivial k H (Extra K k)) a poly (liftMass k x) i hi

omit [CharP k 2] in
theorem bits_zero : bitsFive a x 0 = (0,1) := by simp [bitsFive,liftMass]

omit [CharP k 2] in
theorem bits_lower (i : ℕ) (lo : 4 ≤ i) :
    bitsFive a x i = lowerMap K k (a^(i%4) • Pi.single (x (i/4)) 1) := by
  have h : i/4 ≠ 0 := by omega
  rw [bitsFive,liftMass,ite_eq_right h,map_smul]

omit [CharP k 2] in
theorem bits_last (z : x 63 = 0) (i : ℕ) (hi : i < 256) (lo : 252 ≤ i) :
    bitsFive a x i = a^(i%4) • extraLine K k := by
  have at0 : Pi.single (0 : Space K) (1 : k) = delta K k := by
    funext y
    simp [Pi.single_apply,delta]
  rw [bits_lower a x i (by omega),show i/4 = 63 by omega,z,at0,map_smul]
  rfl

theorem bits_kill (z : x 63 = 0) (i : ℕ) (hi : i < 256) (lo : 252 ≤ i) :
    projectEven (bitsFive a x i) = 0 := by
  rw [bits_last a x z i hi lo,map_smul,project_line,smul_zero]

def RowFive : Prop := ∀ i < 256, 4 ≤ i → ∀ g : Gen,
  lineEntry (readColumn (bitsFive a x) g i) = a^(i%4) *
    (character t root (PresentedGroup.of g) ^ 2 *
      inverseValue R C D root (PresentedGroup.of g) (x (i/4)) ^ 4)

omit [N.Normal] in
theorem tested_blocks [PerfectRing k 2] (poly : a^4 = 1+a) (z : x 63 = 0)
    (cols : ProjectedColumns R C D root (bitsFive a x))
    (row : RowFive R C D root a x) : Blocks R C D root (bitsFive a x) := by
  apply blocks_of_rows R C D root (other (other D)) (opposite_five D)
  refine ⟨⟨a,bits_powers a x poly⟩,?_,bits_kill a x z,fun g => cols g 0 (by decide),
    fun g i hi _ => projected_action R C D root _ (bits_kill a x z) cols g i hi,?_⟩
  · rw [bits_zero]; rfl
  intro i hi lo
  refine ⟨_,_,bits_lower a x i lo,fun g => ?_⟩
  rw [fourth_power]
  exact row i hi lo g


end
end ACSP.Hurwitz.FiniteModel
