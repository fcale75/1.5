import ACSP.WeilDeligneMatrices
import ACSP.WildParameterDepth

/-! # Duality preserves the last upper ramification break -/
namespace ACSP.LocalInertia
open Matrix
noncomputable section
variable {K k : Type} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
    [Field k] {φ : wild K →* GL (Fin 2) k} {d : ℚ}

theorem WildUpperBreak.dual (h : WildUpperBreak φ d) :
    WildUpperBreak (dualTwo.comp φ) d := by
  obtain ⟨E,π,b,fd,gal,mem,pos,small,mx,fac,nb,⟨g,hg,move⟩,stop,eq⟩ := h
  exact ⟨E,π,b,fd,gal,mem,pos,small,mx,
    fun u hu => (dualTwo_one _).mpr (fac u hu),nb,
    ⟨g,hg,fun e => move ((dualTwo_one _).mp e)⟩,
    fun u hu => (dualTwo_one _).mpr (stop u hu),eq⟩

end
end ACSP.LocalInertia
