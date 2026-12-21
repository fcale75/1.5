import ACSP.TateLevels

/-! # Changing the lattice on just one symplectic pair

Use the full stabilizer of the changed lattice inside the adelic group,
with the same level away from p. Only the local copy of SL₂ needs to
respect the decomposition into the pair and its complement.
-/
namespace ACSP.Arithmetic.Dihedral.Cyclic
open RankOne Tate Matrix Hermitian.QuaternionModel
open scoped Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem vectors_iff (d : Fin 2 → ℚ_[p]ˣ) (x : Fin 2 → ℚ_[p]) :
    x ∈ vectors d ↔ ∀ j, x j / (d j).val ∈ PadicInt.subring p := by
  constructor
  · rintro ⟨v,rfl⟩ j
    change ((Matrix.diagonal _) *ᵥ _) j / _ ∈ _
    rw [mulVec_diagonal,mul_div_cancel_left₀ _ (d j).ne_zero]
    exact (v j).property
  · intro hx
    refine ⟨fun j => (⟨_,hx j⟩ : ℤ_[p]),?_⟩
    ext j
    change ((Matrix.diagonal _) *ᵥ _) j = _
    rw [mulVec_diagonal]
    exact mul_div_cancel₀ _ (d j).ne_zero

theorem vectors_open (d : Fin 2 → ℚ_[p]ˣ) : IsOpen (vectors d) := by
  have op : IsOpen (PadicInt.subring p : Set ℚ_[p]) := by
    have eq : (PadicInt.subring p : Set ℚ_[p]) = Set.range (fun x : ℤ_[p] => (x : ℚ_[p])) := by
      ext x
      exact ⟨fun h => ⟨⟨x,h⟩,rfl⟩,by rintro ⟨y,rfl⟩; exact y.property⟩
    rw [eq]
    exact PadicInt.isOpenEmbedding_coe.isOpen_range
  have eq : vectors d = ⋂ j, (fun x : Fin 2 → ℚ_[p] => x j / (d j).val) ⁻¹'
      (PadicInt.subring p : Set ℚ_[p]) := by
    ext x
    rw [vectors_iff,Set.mem_iInter]
    rfl
  rw [eq]
  exact isOpen_iInter_of_finite fun j => op.preimage ((continuous_apply j).div_const _)

theorem vectors_compact (d : Fin 2 → ℚ_[p]ˣ) : IsCompact (vectors d) := by
  apply isCompact_range
  apply continuous_pi
  intro i
  change Continuous (fun x : Fin 2 → ℤ_[p] =>
    ((Matrix.diagonal (fun j => (d j).val)) *ᵥ (fun j => (x j : ℚ_[p]))) i)
  simp only [mulVec_diagonal]
  exact continuous_const.mul (continuous_subtype_val.comp (continuous_apply i))

variable {A X : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [TopologicalSpace X]

structure Block (p : ℕ) [Fact p.Prime] (A X : Type) [Group A] [TopologicalSpace A]
    [TopologicalSpace X] where
  ι : Group₂ ℚ_[p] →* A
  τ : A →* Equiv.Perm ((Fin 2 → ℚ_[p]) × X)
  continuous : Continuous (fun z : A × ((Fin 2 → ℚ_[p]) × X) => τ z.1 z.2)
  pair_action : ∀ g v w, τ (ι g) (v,w) = (g.val *ᵥ v,w)
  rest : Set X
  op : IsOpen rest
  cp : IsCompact rest
  away : OpenSubgroup A
  outside : ∀ g, ι g ∈ away

namespace Block
variable (B : Block p A X) (d : Fin 2 → ℚ_[p]ˣ)

def preserves : Set A := {a | Set.MapsTo (B.τ a) (vectors d ×ˢ B.rest) (vectors d ×ˢ B.rest)}

omit [IsTopologicalGroup A] in
theorem preserves_open : IsOpen (B.preserves d) := by
  rw [isOpen_iff_mem_nhds]
  intro g hg
  have ct := ((vectors_open d).prod B.op).preimage B.continuous
  obtain ⟨U,W,ou,_,u,w,uw⟩ := generalized_tube_lemma (isCompact_singleton (x := g))
    ((vectors_compact d).prod B.cp) ct (by
      rintro ⟨k,x⟩ ⟨h,hx⟩
      change k = g at h
      subst k
      exact hg hx)
  exact Filter.mem_of_superset (ou.mem_nhds (u rfl))
    fun k hk x hx => uw (show (k,x) ∈ U ×ˢ W from ⟨hk,w hx⟩)

def level : OpenSubgroup A where
  carrier := {g | g ∈ B.away ∧ g ∈ B.preserves d ∧ g⁻¹ ∈ B.preserves d}
  one_mem' := by
    change 1 ∈ B.away ∧ _ ∧ _
    rw [inv_one]
    have e : 1 ∈ B.preserves d := by
      change Set.MapsTo (B.τ 1) _ _
      rw [map_one]
      exact fun _ h => h
    exact ⟨B.away.one_mem,e,e⟩
  inv_mem' := by
    rintro g ⟨a,b,c⟩
    exact ⟨B.away.inv_mem a,c,by rwa [inv_inv]⟩
  mul_mem' := by
    rintro g h ⟨a,b,c⟩ ⟨x,y,z⟩
    refine ⟨B.away.mul_mem a x,?_,?_⟩
    · change Set.MapsTo (B.τ (g*h)) _ _
      rw [map_mul]
      exact fun _ e => b (y e)
    · change Set.MapsTo (B.τ (g*h)⁻¹) _ _
      rw [_root_.mul_inv_rev,map_mul]
      exact fun _ e => z (c e)
  isOpen' := B.away.isOpen.inter ((B.preserves_open d).inter
    ((B.preserves_open d).preimage continuous_inv))

theorem admits : Admits B.ι d (B.level d) := by
  intro g h
  refine ⟨B.outside g,?_,?_⟩
  · rintro ⟨v,w⟩ ⟨hv,hw⟩
    rw [B.pair_action]
    exact ⟨(h v).mpr hv,hw⟩
  · rintro ⟨v,w⟩ ⟨hv,hw⟩
    rw [← map_inv,B.pair_action]
    refine ⟨(h _).mp ?_,hw⟩
    rwa [mulVec_mulVec,← Matrix.SpecialLinearGroup.coe_mul,mul_inv_cancel,
      Matrix.SpecialLinearGroup.coe_one,one_mulVec]

end Block
end
end ACSP.Arithmetic.Dihedral.Cyclic
