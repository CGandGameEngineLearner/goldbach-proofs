module

public import EHP.Certificates.FiniteInterpolationData

@[expose] public section
namespace EHP.Certificates.Interpolation

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def row64 : InterpolationRow :=
  ⟨13, 61/100, 23/100, 7/50, 1/20, 1, 71/250, 1208925819614629174706176, #[0, 259931967907270536, 279589147283747565, 199757168980570241, 106504739729256455, 45113797220212500, 15769909306152993, 4659309960977859, 1179891289801062, 257250689285963, 47887689881237, 7348393022586, 827521736778]⟩

theorem checked64 : row64.valid 64 := by
  decide +kernel

end EHP.Certificates.Interpolation
