import Conjectures.TwinPrimes.Bgp212VariationalCertificate.ExpansionCheck0

section
namespace Bgp212.SquareH
set_option maxRecDepth 40960 in
set_option maxHeartbeats 32000000 in
theorem fast_ok15 : Ranked.boundedCheck 15 13168189440000 (ps15.flatMap fun ab => pProd ab.1 ab.2) ms15 = true := by decide +kernel
end Bgp212.SquareH
end

section
namespace Bgp212.SquareH
set_option maxRecDepth 40960 in
set_option maxHeartbeats 32000000 in
theorem fast_ok16 : Ranked.boundedCheck 16 13168189440000 (ps16.flatMap fun ab => pProd ab.1 ab.2) ms16 = true := by decide +kernel
end Bgp212.SquareH
end
