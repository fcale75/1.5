import ACSP.PrimeConjugation

/-! # The cyclic auxiliary field in the Frobenius argument -/
namespace ACSP.FiniteIdeles
open NumberField IsDedekindDomain IntermediateField Hermitian Auxiliary
open RationalPlace
noncomputable section
namespace Progression
variable {F : Type} [Field F] [NumberField F]
local notation "Ω" => AlgebraicClosure F
local notation "Pl" => HeightOneSpectrum (𝓞 F)

theorem fixed_finite {H : Subgroup (Galois F)} (op : IsOpen (H : Set (Galois F))) :
    FiniteDimensional F (fixedField H) ∧ (fixedField H).fixingSubgroup = H := by
  let C : ClosedSubgroup (Galois F) := ⟨H,H.isClosed_of_isOpen op⟩
  have eq : (fixedField H).fixingSubgroup = H := InfiniteGalois.fixingSubgroup_fixedField C
  exact ⟨(InfiniteGalois.isOpen_iff_finite _).mp (by rw [eq]; exact op),eq⟩

variable {H : Type} [Group H] [Finite H] (π : Galois F →* H)

/-- The new prime p has two properties. Its unit group has order divisible
by the order of the prescribed element. Also the mod p cyclotomic character
is still surjective on the kernel of the old quotient. -/
theorem independent (op : IsOpen (π.ker : Set (Galois F))) (g : Galois F) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (ζ : Ω) (hζ : IsPrimitiveRoot ζ p),
      orderOf (π g) ∣ p-1 ∧ ∀ a : (ZMod p)ˣ, ∃ h ∈ π.ker, hζ.autToPow F h = a := by
  obtain ⟨finite,eq⟩ := fixed_finite op
  let E := fixedField π.ker
  have : NumberField E := NumberField.of_module_finite F E
  obtain ⟨p,hp,dv,⟨ι⟩⟩ := auxiliary E (orderOf_pos (π g)).ne'
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω p
  refine ⟨p,hp,ζ,hζ,dv,?_⟩
  rw [← eq]
  exact on_fixing E ι hζ

variable {p : ℕ} [Fact p.Prime] {ζ : AlgebraicClosure F}

omit [NumberField F] [Finite H] in
theorem cyclic_open (op : IsOpen (π.ker : Set (Galois F))) (hζ : IsPrimitiveRoot ζ p)
    (b : H × (ZMod p)ˣ) :
    IsOpen (((Subgroup.zpowers b).comap (π.prod (hζ.autToPow F))) : Set (Galois F)) := by
  apply Subgroup.isOpen_mono (H₁ := π.ker ⊓ MulAction.stabilizer (Galois F) ζ) _
    (op.inter (stabilizer_isOpen_of_isIntegral ζ))
  intro t ht
  have e : hζ.autToPow F t = 1 := by
    apply Units.ext
    apply ZMod.val_injective
    apply hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
    rw [hζ.autToPow_spec F t,← map_one (hζ.autToPow F),hζ.autToPow_spec F 1]
    exact ht.2
  change (π t,hζ.autToPow F t) ∈ Subgroup.zpowers b
  rw [e,MonoidHom.mem_ker.mp ht.1]
  exact Subgroup.one_mem _

omit [NumberField F] [Finite H] in
theorem cyclic_fiber {a x : H} {c : (ZMod p)ˣ} (dv : orderOf a ∣ orderOf c)
    (h : (x,c) ∈ Subgroup.zpowers (a,c)) : x = a := by
  obtain ⟨n,eq⟩ := Subgroup.mem_zpowers_iff.mp h
  have fst : a^n = x := congrArg Prod.fst eq
  have snd : c^n = c^ (1:ℤ) := (congrArg Prod.snd eq).trans (zpow_one _).symm
  exact fst.symm.trans ((zpow_eq_zpow_iff_modEq.mpr
    (Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr dv) (zpow_eq_zpow_iff_modEq.mp snd))).trans
    (zpow_one _))

/-- In the new fixed field every power of a primitive residue class c
occurs. Above c itself the original quotient has just the desired value. -/
theorem cyclic_field (op : IsOpen (π.ker : Set (Galois F))) (g : Galois F) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (c : (ZMod p)ˣ) (ζ : Ω) (hζ : IsPrimitiveRoot ζ p)
      (E : IntermediateField F Ω), FiniteDimensional F E ∧ orderOf c = p-1 ∧
      (∃ u ∈ E.fixingSubgroup, hζ.autToPow F u = c) ∧
      ∀ t ∈ E.fixingSubgroup, hζ.autToPow F t = c → π t = π g := by
  obtain ⟨l,hl,z,hz,dv,sur⟩ := independent π op g
  obtain ⟨c,hc⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod l)ˣ)
  rw [Nat.card_eq_fintype_card,ZMod.card_units] at hc
  obtain ⟨h,ker,val⟩ := sur ((hz.autToPow F g)⁻¹*c)
  obtain ⟨fin,eq⟩ := fixed_finite (cyclic_open π op hz (π g,c))
  refine ⟨l,hl,c,z,hz,_,fin,hc,?_⟩
  rw [eq]
  have e : hz.autToPow F (g*h) = c := by rw [map_mul,val,mul_inv_cancel_left]
  refine ⟨⟨g*h,?_,e⟩,fun t ht htc => cyclic_fiber (c := c) (by rw [hc]; exact dv) ?_⟩
  · change (π (g*h),hz.autToPow F (g*h)) ∈ Subgroup.zpowers (π g,c)
    rw [map_mul,MonoidHom.mem_ker.mp ker,mul_one,e]
    exact Subgroup.mem_zpowers _
  · change (π t,hz.autToPow F t) ∈ Subgroup.zpowers (π g,c) at ht
    rwa [htc] at ht

end Progression
end
end ACSP.FiniteIdeles
