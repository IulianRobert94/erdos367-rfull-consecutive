\\ Main-session check of Theorem C / D (own code).
p=-2624400*t^5+1822500*t^4-510300*t^3+72000*t^2-5120*t+147;
q=60*t^2-15*t+1; c=810*t^2-225*t+16; rho=3240*t^2-990*t+79;
s=6*z^5-15*z^4+10*z^3;
n=10^4*t^3*q;
print("(I)  q(p(t)) == 4 c^3 q rho : ", subst(q,t,p) == 4*c^3*q*rho);
print("(II) n(t)-1 == (10t-1)^3 (600t^2+30t+1) : ", n-1 == (10*t-1)^3*(600*t^2+30*t+1));
print("     n(t) == s(10t) : ", n == subst(s,z,10*t));
print("q has no real roots: disc = ", poldisc(q), " ; p(t) mod 10 constant term ", polcoeff(p,0)%10, " and other coeffs mod 10: ", vector(5,i,polcoeff(p,i)%10));
\\ trivalence of s o Phat, Phat(z) = 10 p(z/10)
Ph=10*subst(p,t,z/10);
F=subst(s,z,Ph); D=deriv(F);
h=D/content(D); g=gcd(h,deriv(h)); hs=h/g;   \\ hs = squarefree radical of D
print("deg F = ", poldegree(F), " ; D = const * g^... : deg(radical) = ", poldegree(hs), " ; D/radical^2 constant? ", poldegree(h/(hs^2))==0 && denominator(content(h/(hs^2)))>0 );
print("critical values in {0,1}: F*(F-1) divisible by radical(D): ", ((F*(F-1)) % hs)==0);
print("Phat critical values: Phat' = ", factor(deriv(Ph)));
\\ certificates: B3 bound and exponent for k = 0..6, starting t0 = 1
B3(m)={my(f=factor(m)); prod(i=1,#f~, if(f[i,2]>=3, f[i,1]^f[i,2], 1))};
{tk=1; prodc=1; for(k=0,6,
   my(nk=subst(n,t,tk), cert=10^4*4^k*abs(tk)^3*prodc^3*abs(10*tk-1)^3);
   \\ divisibility certificates
   my(ok1 = (nk % (abs(tk)^3*prodc^3))==0 && ((nk-1) % abs(10*tk-1)^3)==0 && valuation(nk,2)>=4+2*k && valuation(nk,5)>=4);
   my(line=Strprintf("k=%d digits|n|=%d  certificate divides: %d  log(cert)-1.5log|n|+k log2 = %.6f  exponent(cert)=%.5f", k, #digits(abs(nk)), ok1, log(cert)-1.5*log(abs(nk))+k*log(2), log(cert)/log(abs(nk))));
   if(k<=1, my(bb=B3(abs(nk))*B3(abs(nk-1))); line=Strprintf("%s  TRUE B3*B3>=cert: %d, true exponent %.5f", line, bb>=cert, log(bb)/log(abs(nk))));
   print(line);
   prodc*=abs(subst(c,t,tk)); tk=subst(p,t,tk));}
