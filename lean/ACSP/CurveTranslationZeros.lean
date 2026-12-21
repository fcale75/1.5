import ACSP.CurveProjectivePair
import ACSP.JointSupport

/-! # Nontriviality on E[p] from the zeros of a section

If the lifts all commuted, a common eigenvector would have a
translation-invariant zero set. A nonempty orbit already has p²
points and the degree of the line bundle is p.
-/
namespace ACSP.Inversion.HamiltonCurve.Translations
open Module
open scoped Classical
noncomputable section
variable {k V : Type} [Field k] [AddCommGroup V] [Module k V] [IsAlgClosed k]

theorem common_line [FiniteDimensional k V] [Nontrivial V]
    (T : Set (End k V)) (comm : ∀ b ∈ T, ∀ c ∈ T, ∀ y, b (c y) = c (b y)) :
    ∃ y : V, y ≠ 0 ∧ ∀ b ∈ T, ∃ c : k, b y = c • y := by
  let a := algebraMap k (End k V)
  let S := T ∪ Set.range a
  have sc : ∀ b ∈ S, ∀ c ∈ S, ∀ y, b (c y) = c (b y) := by
    rintro b (hb|⟨x,rfl⟩) c (hc|⟨z,rfl⟩) y
    · exact comm b hb c hc y
    · exact map_smul b z y
    · exact (map_smul c x y).symm
    · exact map_smul (a x) z y
  obtain ⟨v,nv⟩ := exists_ne (0:V)
  obtain ⟨y,_,ny,_,eig⟩ := Picard.joint_support a (RingHom.id k) S sc
    (fun z => Or.inr ⟨z,rfl⟩) (U := ⊤) inferInstance
    (fun _ _ _ _ => Submodule.mem_top) (v := v) Submodule.mem_top
    (fun z nz => smul_ne_zero (show z ≠ 0 from nz) nv)
  exact ⟨y,ny,fun b hb => eig b (Or.inl hb)⟩

variable [CharP k 2] {p : ℕ} [hp : Fact p.Prime] (L : Translations k V p)

omit [IsAlgClosed k] [Fact p.Prime] in
structure Zeros (L : Translations k V p) where
  set : V → Finset (Points k)
  some_zero : ∀ z, z ≠ 0 → (set z).Nonempty
  bound : ∀ z, z ≠ 0 → (set z).card ≤ p
  scale : ∀ z (a : k), a ≠ 0 → set (a • z) = set z
  translate : ∀ u, p • u = 0 → ∀ z x, x ∈ set (L.op u z) ↔ x + u ∈ set z

theorem nontrivial_pair [FiniteDimensional k V] (odd : Odd p) (D : L.Zeros) :
    ∃ x y : Points k, p • x = 0 ∧ p • y = 0 ∧ L.pair x y ≠ 0 := by
  by_contra! trivial
  have := L.nonzero
  let T := {b : End k V | ∃ x, p • x = 0 ∧ (L.op x).toLinearMap = b}
  have comm : ∀ b ∈ T, ∀ c ∈ T, ∀ y, b (c y) = c (b y) := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ z
    have e := L.law hx hy z
    rw [trivial x y hx hy] at e
    exact e.trans (one_smul k _)
  obtain ⟨z,nz,eig⟩ := common_line T comm
  obtain ⟨a,ha⟩ := D.some_zero z nz
  let U := {x : Points k // p • x = 0}
  have mem (u : U) : a + u.val ∈ D.set z := by
    obtain ⟨c,hc⟩ := eig _ ⟨u.val,u.property,rfl⟩
    change L.op u.val z = c • z at hc
    have nc : c ≠ 0 := by
      intro eq
      apply (L.op u.val).map_ne_zero_iff.mpr nz
      rw [hc,eq,zero_smul]
    rw [← D.translate _ u.property,hc,D.scale _ _ nc]
    exact ha
  let f : U → ↥(D.set z) := fun u => ⟨_,mem u⟩
  have inj : Function.Injective f :=
    fun u v e => Subtype.ext (add_left_cancel (congrArg Subtype.val e))
  have h := Nat.card_le_card_of_injective f inj
  rw [show Nat.card U = p^2 from torsion_card k odd,Nat.card_eq_fintype_card,
    Fintype.card_coe] at h
  have gt := hp.out.one_lt
  nlinarith [h.trans (D.bound z nz)]

end
end ACSP.Inversion.HamiltonCurve.Translations
