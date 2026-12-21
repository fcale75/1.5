import ACSP.InversionWitness

/-! # The involution on the ordinary cohomology of the complement -/
namespace ACSP.Inversion.Cover
noncomputable section
variable {k : Type} [Field k] (V : Cover k)

def ordinaryInversion : V.H →ₗ[k] V.H :=
  V.boundary.range.mapQ V.boundary.range V.onZ (by
    rintro _ ⟨a,rfl⟩
    exact ⟨V.s 0 a,(V.on_boundary a).symm⟩)

theorem ordinary_forget (m : V.idealH) :
    V.ordinaryInversion (V.forget m) = V.forget (V.onIdeal m) := by
  obtain ⟨z,rfl⟩ := V.B₀.mkQ_surjective m
  rfl

theorem ordinary_twice (v : V.H) :
    V.ordinaryInversion (V.ordinaryInversion v) = v := by
  obtain ⟨z,rfl⟩ := V.boundary.range.mkQ_surjective v
  exact congrArg V.boundary.range.mkQ
    (show V.onZ (V.onZ z) = z from Subtype.ext (V.inv 1 z.val))

variable {V}

theorem Square.ordinary_nontrivial [CharP k 2] (Q : V.Square) : Nontrivial V.H := by
  obtain ⟨z,_,hz⟩ := Q.witness
  exact ⟨z,0,fun e => (hz 0 ((map_zero _).trans e.symm)).2 (map_zero _)⟩

end
end ACSP.Inversion.Cover
