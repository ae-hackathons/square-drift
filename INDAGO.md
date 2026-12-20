# Indago verification for Unavoidable Anagrams

Checked [revision 54f194ba](https://github.com/ae-hackathons/square-drift/tree/54f194baae759db7c21fd6d28df5f098805ee059) with Lean and Mathlib 4.19.0.

## Local kernel replay

All 34 theorem declarations passed Indago’s local Lean checks module by module. The combined run printed an internal Lean error about duplicate private names. No checked module had a kernel rejection. The theorem dependencies used only standard Lean axioms.

The local run used [Indago’s Check.lean](https://github.com/ae-hackathons/indago/blob/5411ece1c63b38e4ed3aba070a323145e93eec06/backend/proofaudit/checks/lean/Check.lean) on macOS. Each source was compiled in dependency order. The checker read the compiled modules as data and replayed the declarations in Lean’s kernel. This checks the formal statements as written. Establishing whether they capture the claims in the paper requires a separate review.

The combined replay reported no rejections but printed a panic about two generated proof names in Cover and Words. I checked each of the eight modules separately with its compiled dependencies. Those runs completed without the panic and returned the same theorem statements. The separate runs rely on prior modules as imports. The JavaScript tests also checked 524,286 binary words through length 18.

No hosted paper verdict is available for this revision.

| Module | Theorem declarations |
|---|---:|
| [SquareDrift/Cover.lean](https://github.com/ae-hackathons/square-drift/blob/54f194baae759db7c21fd6d28df5f098805ee059/SquareDrift/Cover.lean) | 3 |
| [SquareDrift/Barrier.lean](https://github.com/ae-hackathons/square-drift/blob/54f194baae759db7c21fd6d28df5f098805ee059/SquareDrift/Barrier.lean) | 4 |
| [SquareDrift/OneSign.lean](https://github.com/ae-hackathons/square-drift/blob/54f194baae759db7c21fd6d28df5f098805ee059/SquareDrift/OneSign.lean) | 3 |
| [SquareDrift/Sparse.lean](https://github.com/ae-hackathons/square-drift/blob/54f194baae759db7c21fd6d28df5f098805ee059/SquareDrift/Sparse.lean) | 2 |
| [SquareDrift/Windows.lean](https://github.com/ae-hackathons/square-drift/blob/54f194baae759db7c21fd6d28df5f098805ee059/SquareDrift/Windows.lean) | 7 |
| [SquareDrift/Bands.lean](https://github.com/ae-hackathons/square-drift/blob/54f194baae759db7c21fd6d28df5f098805ee059/SquareDrift/Bands.lean) | 4 |
| [SquareDrift/Words.lean](https://github.com/ae-hackathons/square-drift/blob/54f194baae759db7c21fd6d28df5f098805ee059/SquareDrift/Words.lean) | 6 |
| [SquareDrift.lean](https://github.com/ae-hackathons/square-drift/blob/54f194baae759db7c21fd6d28df5f098805ee059/SquareDrift.lean) | 5 |
| **Total** | **34** |
