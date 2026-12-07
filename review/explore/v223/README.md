# explore/v223 (v2.23): the class rising at L - 1 (Theorem S88)

1. s88_probe.py: tails, U parts, K/P rows; (C1) and the K/P condition on the base domain (66 U parts fail, all rows pass).
2. s88_open.py: splits and witnesses (8 by splits; witnesses at T = 2 only at first: T < 4 is outside the theorem).
3. /tmp checks (recorded in notes/S88.md): with T >= 4 and the extra last form 'L+1' of even T, 24 first-family U parts have
   F < 0, the 32 others hold with margin about 7 % (even T) and 0 (odd T); the sided bound of h_{L-2} is about 16 % too high.
4. chainparts.py, chain_cert.py: the full-support chain bound; exact on samples; certificates fail only for odd tau at even T,
   a = b = 1, c >= 3 (margin -> 0 for large c).
5. s88_cert.py: certificates/s88_cert.json.gz (1,660 U parts, 1,178 K/P rows), 40 s.
6. chain_cert.py (v2.24): tau = 1 slice with exact h_0 and the extra even form, tau >= 3 with realizability bounds; 16 of the
   32 vertex-type U parts certified on the base domain, 16 fail in a, b, c >= 3 at the stop on tier L - 2 (asymptotically tight).
