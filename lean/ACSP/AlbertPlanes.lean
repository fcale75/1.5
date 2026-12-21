import ACSP.AlbertLocalSign

/-!
# Assembling the local data for restriction to quaternionic planes

The condition on the rational lift is an equality of matrices at v.
All planes use the same polynomial in the Jordan multiplication.
-/
namespace ACSP.Cayley.Double
open Matrix Topology LocalPower Detection Hermitian
open scoped commutatorElement
open scoped Matrix.Norms.Elementwise
noncomputable section

variable {K O : Type} [NontriviallyNormedField K] [CompleteSpace K]
    [NormedEntries O] [NormedSpace K O] [StarRing O]
    [IsScalarTower K O O] [SMulCommClass K O O] [FiniteDimensional K O]
    [CharZero K] {d : Kˣ} {S : ScalarStar K O}
local notation "J" => space (weights d) S
local notation "G" => automorphisms (weights d) S

variable [TopologicalSpace (automorphisms (weights d) S)]
    [IsTopologicalGroup (automorphisms (weights d) S)]
    (top : IsInducing (fun g : automorphisms (weights d) S => fun p : space (weights d) S =>
      (g.val p).val))
    {Γ A : Type} [Group Γ] [Group A] [TopologicalSpace A]
    {I : Type} {F B D : I → Type} [∀ i, Group (F i)] [∀ i, Group (B i)]
    [∀ i, Ring (D i)] [∀ i, StarRing (D i)] [∀ i, Algebra K (D i)]
    (Q : ∀ i, QuaternionModel K (D i)) (W : ∀ i, Coordinates K (D i) O)
    {ρ : Γ →* A} {q : ∀ i, F i →* B i} {φ : ∀ i, F i →* Γ} {η : ∀ i, B i →* A}
    {l : ∀ i, Factor (isometries (gram (D := D i) (d:K))) (B i)}
    {v : Factor (automorphisms (weights d) S) A} {s : Γ} {t : automorphisms (weights d) S}

def planes (pr : Continuous v.proj) (inc : Continuous v.incl)
    (fac : ∀ i y, η i ((l i).incl y) = v.incl ((W i).subgroup (Q i) d S y))
    (inv : s * s = 1) (hs : IsAxis (v.proj (ρ s)))
    {a b : K} {r : a^2 + (d:K)*b^2 = 1} (ht : IsRotation d r t)
    (points : ∃ U : Set A, IsOpen U ∧ (1 : A) ∈ closure U ∧
      ∀ γ, ρ γ ∈ U → ∃ i, ∃ x : F i, φ i x = ⁅γ,s⁆ ∧
        let p := (moved (v.proj (ρ γ))).val
        (W i).join ((l i).proj (q i x) * axis d).val.val 0 = p + p - 1) :
    Planes (albertAction top) (MonoidHom.id Γ) ρ q φ η l v s (v.incl t) (fun i => Mat (D i)) where
  X := pointSign d S
  sq := (jordanProduct_apply _ _).trans sign_square
  inv := inv
  base := reflect_axis top hs
  proj := pr
  incl := inc
  Q i := (W i).unitary (Q i) d
  localMap i := (W i).subgroup (Q i) d S
  factor := fac
  axis i := axis d
  image i := (W i).axis_image (Q i) d
  fixed i := (W i).unique_axis (Q i) hs
  conjugate i := (W i).conjugate_image (Q i) d
  torus i := by
    refine ⟨localRotation (Q i) r,?_⟩
    rw [fac,rotation_image (Q i) d (W i) ht]
  points := by
    obtain ⟨U,op,acc,good⟩ := points
    refine ⟨U,op,acc,?_⟩
    intro γ hg
    obtain ⟨i,x,e,hx⟩ := good γ hg
    refine ⟨i,x,e,?_⟩
    exact hx.trans (sign_moved (v.proj (ρ γ))).symm

end
end ACSP.Cayley.Double
