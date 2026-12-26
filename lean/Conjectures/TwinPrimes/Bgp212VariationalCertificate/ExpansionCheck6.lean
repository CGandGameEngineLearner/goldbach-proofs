import Conjectures.TwinPrimes.Bgp212VariationalCertificate.ExpansionCheck0

section
namespace Bgp212.SquareH
set_option maxRecDepth 40960 in
set_option maxHeartbeats 32000000 in
theorem fast_ok20 : Ranked.boundedCheck 20 13168189440000 (ps20.flatMap fun ab => pProd ab.1 ab.2) ms20 = true := by decide +kernel
end Bgp212.SquareH
end
