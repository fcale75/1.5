import ACSP.AlbertSplitUnits
import ACSP.AlbertSplitQuaternion

/-! # A two-dimensional split torus, with explicit Laurent formulas

In the doubling coordinates, the action is (A,x) ↦ (gAg⁻¹,gx).
The two off-diagonal entries recover the parameters independently. -/
namespace ACSP.Cayley.Double.Corner.Local
open Matrix Entries Module Hermitian Coordinates QuaternionAlgebra
open scoped Matrix Quaternion
noncomputable section
variable {K : Type} [Field K] [CharZero K] {a b : K}
local notation "Quat" => ℍ[K,a,b]

variable {O : Type} [NonAssocRing O] [Module K O] [StarRing O]
    [IsScalarTower K O O] [SMulCommClass K O O]
    (C : Coordinates K ℍ[K,a,b] O) (B : QuaternionModel K ℍ[K,a,b]) (d : Kˣ) (S : ScalarStar K O)
local notation "J" => space (weights d) S
local notation "G" => automorphisms (weights d) S

def laurentMatrix (a b : K) (t : Kˣ × Kˣ) : Mat ℍ[K,a,b] :=
  diagonal ![splitUnit a b t.2,splitUnit a b t.1,1]

def readUnit (x : O) : K := (C.pair x).1.re + (C.pair x).1.imI

def readPair (g : G) : K × K :=
  (readUnit C ((g.val (offIn 1 2 (by decide) 1)).val 1 2),
    readUnit C ((g.val (offIn 0 2 (by decide) 1)).val 0 2))

def twoParameters (d : Kˣ) (S : ScalarStar K O) : Prop :=
  ∃ (a b : K) (C : Coordinates K ℍ[K,a,b] O) (τ : Kˣ × Kˣ →* automorphisms (weights d) S),
    a = 1 ∧ b ≠ 0 ∧ Function.Injective τ ∧
    (∀ t, readPair C d S (τ t) = (t.1.val,t.2.val)) ∧
    ∀ t (p : space (weights d) S), let z := C.decode d p.val
      ((τ t).val p).val = C.encode d
        (laurentMatrix a b t * z.1 * laurentMatrix a b t⁻¹, laurentMatrix a b t *ᵥ z.2)

set_option maxHeartbeats 1900000
include C B in
theorem split_action (ha : a = 1) (hb : b ≠ 0) : twoParameters d S := by
  let g := splitDiagonal B d ha
  let τ := (C.subgroup B d S).comp g
  have read (t : Kˣ × Kˣ) : readPair C d S (τ t) = (t.1.val,t.2.val) := by
    obtain ⟨_,y,z⟩ := unitDiagonal_effect (d := d) (S := S) C B (splitPair ha b t)
    change (τ t).val (offIn 1 2 (by decide) 1) = _ at y
    change (τ t).val (offIn 0 2 (by decide) 1) = _ at z
    unfold readPair
    rw [y,z]
    simp [off_val,readUnit,C.pair_incl,splitPair,splitUnit_coord]
  refine ⟨a,b,C,τ,ha,hb,?_,read,?_⟩
  · intro t u e
    have h := read t
    rw [e,read] at h
    exact Prod.ext (Units.ext (congrArg Prod.fst h.symm)) (Units.ext (congrArg Prod.snd h.symm))
  intro t p
  have m (s : Kˣ × Kˣ) : (g s).val.val = laurentMatrix a b s :=
    unitDiagonal_val B (splitPair ha b s)
  have mi : (g t).val.inv = laurentMatrix a b t⁻¹ := by
    rw [← m,map_inv]; rfl
  change C.encode d (act (g t).val (C.decode d p.val)) = _
  simp only [act,conjugate,m,mi]

end
end ACSP.Cayley.Double.Corner.Local

