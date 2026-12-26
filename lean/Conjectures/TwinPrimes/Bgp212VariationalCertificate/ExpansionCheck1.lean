import Conjectures.TwinPrimes.Bgp212VariationalCertificate.ExpansionCheck0

section
namespace Bgp212.SquareH
set_option maxRecDepth 40960 in
set_option maxHeartbeats 32000000 in
theorem fast_ok12 : Ranked.boundedCheck 12 13168189440000 (ps12.flatMap fun ab => pProd ab.1 ab.2) ms12 = true := by decide +kernel
end Bgp212.SquareH
end

section
namespace Bgp212.SquareH
set_option maxRecDepth 40960 in
set_option maxHeartbeats 32000000 in
theorem fast_ok13 : Ranked.boundedCheck 13 13168189440000 (ps13.flatMap fun ab => pProd ab.1 ab.2) ms13 = true := by decide +kernel
end Bgp212.SquareH
end

section
namespace Bgp212.SquareH
set_option maxRecDepth 40960 in
set_option maxHeartbeats 32000000 in
theorem sq_ok14 : Ranked.boundedCheck 14 13168189440000 (ps14.flatMap fun ab => pProd ab.1 ab.2) ms14 = true := by decide +kernel
end Bgp212.SquareH
end
