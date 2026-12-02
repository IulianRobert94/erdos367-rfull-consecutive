\\ Main-session check of Theorem A (own code). B_r(n) = product of p^a || n with a >= r.
Br(n,r)={my(f=factor(n)); prod(i=1,#f~, if(f[i,2]>=r, f[i,1]^f[i,2], 1))};
{forstep(r=2,6,2, my(a=2, P=1, ok=1);
  for(j=1,3, my(N=(2*a-1)^r);
    if((N-1)%(4*a*(a-1)), ok=0);                       \\ 4a(a-1) | (2a-1)^r - 1  (r even)
    P*=N; my(BB=if(j<=2 || r<=4, Br(N,r)*Br(N-1,r), 0));
    if(BB, if(BB<P, ok=0); printf("r=%d j=%d  digits(a_j)=%d  B_r(a_j)B_r(a_j-1) >= a_1...a_j : %d   log ratio exponent = %.4f  (r/(r-1) = %.4f)\n", r, j, #digits(N), BB>=P, log(BB)/log(N), r/(r-1.)));
    a=N);
  print("r=",r," divisibility and inequality ok: ",ok));}
